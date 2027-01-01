module

public import PureVeir.Proof.RcRet.Gen
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.Pointer.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Code whose blocks return

`CTriple` and `CTripleJ` for runs that return, with their rules (see `RcRet/Gen.lean`).
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Steps of `runFrom` -/

theorem runFrom_append (bs : List MBlock) (f : Nat) (ops₁ ops₂ : List MOp) (term : MTerm)
    (regs : Regs) (m : MemoryState) :
    runFrom T call bs f (ops₁ ++ ops₂) term regs m =
      (execOps T call ops₁ (regs, m) >>= fun s => runFrom T call bs f ops₂ term s.1 s.2) := by
  rw [runFrom_succ T call bs 0 f, execOps_append, Interp.bind_assoc']
  congr 1
  funext s
  rw [runFrom_succ T call bs 0 f]

theorem runFrom_br {bs : List MBlock} {f : Nat}
    {ops : List MOp} {l : String} {args : List MArg} {regs regs₁ regs₂ : Regs}
    {m m₁ : MemoryState} {vs : List RuntimeValue} {b : MBlock}
    (hops : execOps T call ops (regs, m) = .ok (regs₁, m₁))
    (hargs : args.mapM (fun a => regs₁ a.1) = some vs) (he : Enter bs l regs₁ vs b regs₂) :
    runFrom T call bs (f + 1) ops (.br l args) regs m =
      runFrom T call bs f b.ops.toList b.term regs₂ m₁ := by
  rw [runFrom_succ T call bs f]
  simp only [termExit, hops, Interp.bind_ok, hargs, he.1, he.2]

theorem runFrom_condBr {bs : List MBlock} {f : Nat}
    {ops : List MOp} {c lt le : String} {regs regs₁ regs₂ : Regs}
    {m m₁ : MemoryState} {b : MBlock} {bit : BitVec 1}
    (hops : execOps T call ops (regs, m) = .ok (regs₁, m₁))
    (hc : regs₁ c = some (.int 1 (.val bit)))
    (he : Enter bs (if bit = 1 then lt else le) regs₁ [] b regs₂) :
    runFrom T call bs (f + 1) ops (.condBr c lt [] le []) regs m =
      runFrom T call bs f b.ops.toList b.term regs₂ m₁ := by
  rw [runFrom_succ T call bs f]
  simp only [termExit, hops, Interp.bind_ok, hc]
  by_cases hb : bit = 1
  · simp only [hb, ite_true] at he ⊢
    simp only [Interp.bind_ok, List.mapM_nil, Option.pure_def, he.1, he.2]
  · simp only [hb, ite_false] at he ⊢
    simp only [Interp.bind_ok, List.mapM_nil, Option.pure_def, he.1, he.2]

/-- The switch on an integer register: the jump to the selected block without arguments. -/
theorem runFrom_switch_to {bs : List MBlock} {f : Nat} {v d : String} {w : Nat}
    {cases : List (Nat × String)} {regs : Regs} {m : MemoryState} {x : BitVec w} {b : MBlock}
    (hv : regs.int v w = some (.val x))
    (hb : blockOf bs (((cases.find? fun c => BitVec.ofNat w c.1 == x).map (·.2)).getD d) = some b)
    (ha : b.args = []) :
    runFrom T call bs (f + 1) [] (.switch v (.i w) d cases) regs m =
      runFrom T call bs f b.ops.toList b.term regs m := by
  rw [runFrom_succ T call bs f]
  simp only [termExit, execOps_nil, Interp.bind_ok, hv, hb, ha, List.mapM_nil, Option.pure_def]
  rfl

def CTriple (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (g : GenM Unit)
    (P : List MBlock → Nat → Regs → MemoryState → Prop) (Q : RuntimeValue → MemoryState → Prop) :
    Prop :=
  ∀ fs ms fs' ms', g ctx fs ms = .ok (((), fs'), ms') →
    fs.next ≤ fs'.next ∧ ∃ new term more,
      fs'.blocks = (fs.blocks.push (closeBlock fs new term)) ++ more.toArray ∧
      LabelsIn fs.next fs'.next more ∧
      ∀ bs, Resolves bs more → ∀ regs m, P bs fs.next regs m → ∀ f,
        OkOrFail (runFrom T call bs f new term regs m) fun s => Q s.1 s.2


theorem CTriple.conseq {g : GenM Unit} {P P' : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q Q' : RuntimeValue → MemoryState → Prop} (h : CTriple ctx T call g P Q)
    (hP : ∀ bs n r m, P' bs n r m → P bs n r m) (hQ : ∀ rv m, Q rv m → Q' rv m) :
    CTriple ctx T call g P' Q' := by
  intro fs ms fs' ms' hr
  obtain ⟨hn, new, term, more, hb, hl, hs⟩ := h fs ms fs' ms' hr
  exact ⟨hn, new, term, more, hb, hl, fun bs hres regs m hp f =>
    (hs bs hres regs m (hP _ _ _ _ hp) f).mono fun s h => hQ _ _ h⟩

/-- Several instances of a `CTriple` for the same generator combine. -/
theorem CTriple.of_forall {ι : Type} [Inhabited ι] {g : GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Pi : ι → List MBlock → Nat → Regs → MemoryState → Prop}
    {Q : ι → RuntimeValue → MemoryState → Prop} {Q' : RuntimeValue → MemoryState → Prop}
    (h : ∀ i, CTriple ctx T call g (Pi i) (Q i))
    (hP : ∀ bs n r m, P bs n r m → ∃ i, Pi i bs n r m ∧ ∀ rv m', Q i rv m' → Q' rv m') :
    CTriple ctx T call g P Q' := by
  intro fs ms fs' ms' hr
  obtain ⟨hn, new, term, more, hb, hl, -⟩ := h default fs ms fs' ms' hr
  refine ⟨hn, new, term, more, hb, hl, fun bs hres regs m hp f => ?_⟩
  obtain ⟨i, hi, hQ⟩ := hP _ _ _ _ hp
  obtain ⟨-, new', term', more', hb', -, hs'⟩ := h i fs ms fs' ms' hr
  obtain ⟨rfl, rfl, rfl⟩ := closeBlock_inj (hb.symm.trans hb')
  exact (hs' bs hres regs m hi f).mono fun s h => hQ _ _ h

/-- A `RetTriple` closes the current block with `return` and appends nothing else. -/
theorem CTriple.ofRet {g : GenM Unit} {P : Nat → Regs → MemoryState → Prop}
    {Q : RuntimeValue → MemoryState → Prop} (h : RetTriple ctx T call g P Q)
    (hmono : ∀ fs ms fs' ms', g ctx fs ms = .ok (((), fs'), ms') → fs.next ≤ fs'.next) :
    CTriple ctx T call g (fun _ => P) Q := by
  intro fs ms fs' ms' hr
  obtain ⟨new, v, ty, hb, hs⟩ := h fs ms fs' ms' hr
  have hn := hmono fs ms fs' ms' hr
  refine ⟨hn, new, .ret (v, ty), [], by rw [hb]; rfl, LabelsIn.nil _ _, fun bs _ regs m hp f => ?_⟩
  rw [runFrom_succ T call bs 0 f]
  refine (hs regs m hp).bind fun s ⟨rv, h1, h2⟩ => ?_
  simp only [termExit, Interp.bind_ok, h1]
  exact OkOrFail.ok h2

theorem CTriple.bind {α : Type} {g : GenM α} {k : α → GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q' : List MBlock → α → Nat → Regs → MemoryState → Prop}
    {R : RuntimeValue → MemoryState → Prop}
    (hg : ∀ bs, Triple ctx T call g (P bs) (Q' bs))
    (hk : ∀ a, CTriple ctx T call (k a) (fun bs => Q' bs a) R) :
    CTriple ctx T call (g >>= k) P R := by
  intro fs ms fs'' ms'' h
  change (do let ((a, fs'), ms') ← g ctx fs ms; k a ctx fs' ms') = _ at h
  cases hr : g ctx fs ms with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨⟨a, fs'⟩, ms'⟩ := r
    rw [hr] at h
    change k a ctx fs' ms' = _ at h
    obtain ⟨hb1, hc1, ha1, hn1, new1, ho1, -⟩ := hg [] fs ms a fs' ms' hr
    obtain ⟨hn2, new2, term, more, hb2, hl2, hs2⟩ := hk a fs' ms' fs'' ms'' h
    refine ⟨Nat.le_trans hn1 hn2, new1 ++ new2, term, more, ?_, hl2.mono hn1 (Nat.le_refl _),
      fun bs hres regs m hp f => ?_⟩
    · rw [hb2, hb1]; simp only [closeBlock, hc1, ha1, ho1, Array.append_assoc,
        List.toArray_appendList]; simp
    · obtain ⟨-, -, -, -, new1', ho1', hs1⟩ := hg bs fs ms a fs' ms' hr
      have hnew : new1' = new1 := by
        rw [ho1] at ho1'
        have := congrArg Array.toList ho1'
        simp only [Array.toList_append, List.append_cancel_left_eq] at this
        simpa using this.symm
      subst hnew
      rw [runFrom_append]
      exact (hs1 regs m hp).bind fun s hq => hs2 bs hres s.1 s.2 hq f

theorem CTriple.ret (v : String) (ty : MTy) (Q : RuntimeValue → MemoryState → Prop) :
    CTriple ctx T call (terminate (.ret (v, ty)))
      (fun _ _ regs m => ∃ rv, regs v = some rv ∧ Q rv m) Q :=
  CTriple.ofRet (RetTriple.ret v ty Q) fun fs ms fs' ms' h => by
    change Except.ok (((), { fs with blocks := fs.blocks.push ⟨fs.cur, fs.curArgs, fs.ops, .ret (v, ty)⟩, ops := #[], cur := "dead", curArgs := [] }), ms) = _ at h
    cases h; exact Nat.le_refl _

theorem CTriple.throw {α : Type} {e : CompileError} {f : α → GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop} {Q : RuntimeValue → MemoryState → Prop} :
    CTriple ctx T call ((throw e : GenM α) >>= f) P Q := by
  intro fs ms fs' ms' h; cases h

theorem CTriple.bind_var {env : Compiler.Env} {x : FVarId} {f : String × RTy → GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop} {Q : RuntimeValue → MemoryState → Prop}
    (h : ∀ st, env.vars[x]? = some st → CTriple ctx T call (f st) P Q) :
    CTriple ctx T call (env.var x >>= f) P Q := by
  unfold Compiler.Env.var
  split
  · rename_i st hst
    rw [pure_bind]; exact h st hst
  · exact CTriple.throw

theorem CTriple.bind_read {f : FnCtx → GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop} {Q : RuntimeValue → MemoryState → Prop}
    (h : CTriple ctx T call (f ctx) P Q) :
    CTriple ctx T call ((MonadReader.read : GenM FnCtx) >>= f) P Q := by
  intro fs ms fs' ms' hr
  exact h fs ms fs' ms' hr

/-- `CTriple.bind` with the continuation needed only at the results `a` that a run of `g` can give
    (`S a`). -/
theorem CTriple.bindS {ctx : FnCtx} {α : Type} {g : GenM α} {k : α → GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q' : List MBlock → α → Nat → Regs → MemoryState → Prop}
    {R : RuntimeValue → MemoryState → Prop} {S : α → Prop}
    (hgS : ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') → S a)
    (hg : ∀ bs, Triple ctx T call g (P bs) (Q' bs))
    (hk : ∀ a, S a → CTriple ctx T call (k a) (fun bs => Q' bs a) R) :
    CTriple ctx T call (g >>= k) P R := by
  intro fs ms fs'' ms'' h
  change (do let ((a, fs'), ms') ← g ctx fs ms; k a ctx fs' ms') = _ at h
  cases hr : g ctx fs ms with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨⟨a, fs'⟩, ms'⟩ := r
    rw [hr] at h
    change k a ctx fs' ms' = _ at h
    obtain ⟨hb1, hc1, ha1, hn1, new1, ho1, -⟩ := hg [] fs ms a fs' ms' hr
    obtain ⟨hn2, new2, term, more, hb2, hl2, hs2⟩ := hk a (hgS fs ms a fs' ms' hr) fs' ms' fs'' ms'' h
    refine ⟨Nat.le_trans hn1 hn2, new1 ++ new2, term, more, ?_, hl2.mono hn1 (Nat.le_refl _),
      fun bs hres regs m hp f => ?_⟩
    · rw [hb2, hb1]; simp only [closeBlock, hc1, ha1, ho1, Array.append_assoc,
        List.toArray_appendList]; simp
    · obtain ⟨-, -, -, -, new1', ho1', hs1⟩ := hg bs fs ms a fs' ms' hr
      have hnew : new1' = new1 := by
        rw [ho1] at ho1'
        have := congrArg Array.toList ho1'
        simp only [Array.toList_append, List.append_cancel_left_eq] at this
        simpa using this.symm
      subst hnew
      rw [runFrom_append]
      exact (hs1 regs m hp).bind fun s hq => hs2 bs hres s.1 s.2 hq f

theorem CTriple.br (l : String) (args : List MArg)
    {P : List MBlock → Nat → Regs → MemoryState → Prop} {Q : RuntimeValue → MemoryState → Prop}
    (h : ∀ bs n regs m, P bs n regs m → ∀ f,
      OkOrFail (runFrom T call bs (f + 1) [] (.br l args) regs m) fun s => Q s.1 s.2) :
    CTriple ctx T call (terminate (.br l args)) P Q := by
  intro fs ms fs' ms' hr
  rw [terminate_run] at hr
  cases hr
  refine ⟨Nat.le_refl _, [], .br l args, [], by simp [closeBlock], LabelsIn.nil _ _,
    fun bs _ regs m hp f => ?_⟩
  exact h bs _ regs m hp f

/-- A block closed by `unreachable`, under a precondition that does not hold. -/
theorem CTriple.unreachable {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q : RuntimeValue → MemoryState → Prop} (h : ∀ bs n regs m, P bs n regs m → False) :
    CTriple ctx T call (terminate .unreachable) P Q := by
  intro fs ms fs' ms' hr
  rw [terminate_run] at hr
  cases hr
  exact ⟨Nat.le_refl _, [], .unreachable, [], by simp [closeBlock], LabelsIn.nil _ _,
    fun bs _ regs m hp f => (h bs _ regs m hp).elim⟩

/-- A static fact framed through a `CTriple`. -/
theorem CTriple.frameStatic {g : GenM Unit} {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q : RuntimeValue → MemoryState → Prop} (φ : Prop) (h : CTriple ctx T call g P Q) :
    CTriple ctx T call g (fun bs n r m => P bs n r m ∧ φ) (fun rv m => Q rv m ∧ φ) := by
  intro fs ms fs' ms' hr
  obtain ⟨hn, new, term, more, hb, hl, hs⟩ := h fs ms fs' ms' hr
  exact ⟨hn, new, term, more, hb, hl, fun bs hres regs m hp f =>
    (hs bs hres regs m hp.1 f).mono fun s h => ⟨h, hp.2⟩⟩

/-- A triple with a false precondition, for any post-condition, from any triple of the same code
    (its shape: the blocks and labels the generator makes). -/
theorem CTriple.falsePre {g : GenM Unit} {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q₀ : RuntimeValue → MemoryState → Prop} (h : CTriple ctx T call g P Q₀)
    (Q : RuntimeValue → MemoryState → Prop) : CTriple ctx T call g (fun _ _ _ _ => False) Q := by
  intro fs ms fs' ms' hr
  obtain ⟨hn, new, term, more, hb, hl, -⟩ := h fs ms fs' ms' hr
  exact ⟨hn, new, term, more, hb, hl, fun _ _ _ _ hp => hp.elim⟩


/-- The block of entry `e` and the blocks after it. -/
def ChunkOK (T : MTy → TypeAttr) (call : CallOracle) (cs : Cases .impure)
    (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop) (n₀ : Nat) (e : Nat × String × Nat)
    (c : MBlock × List MBlock) : Prop :=
  c.1.label = e.2.1 ∧ c.1.args = [] ∧ ∃ (h : e.2.2 < cs.alts.size) (ne : Nat), n₀ ≤ ne ∧
    ∀ bs, Resolves bs c.2 → ∀ regs m, Pc cs.alts[e.2.2].getCode bs ne regs m → ∀ f,
      OkOrFail (runFrom T call bs f c.1.ops.toList c.1.term regs m) fun s => Q s.1 s.2

theorem chunks_spec (gen : Code .impure → GenM Unit) (cs : Cases .impure)
    (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (gen cs.alts[j].getCode) (Pc cs.alts[j].getCode) Q) :
    ∀ (L : List (Nat × String × Nat)), (∀ e ∈ L, e.2.2 < cs.alts.size) →
    ∀ fs ms fs' ms', forIn L PUnit.unit (altStep gen cs) ctx fs ms = .ok ((PUnit.unit, fs'), ms') →
      fs.next ≤ fs'.next ∧ ∃ chunks : List (MBlock × List MBlock),
        fs'.blocks = fs.blocks ++ (chunks.flatMap fun c => c.1 :: c.2).toArray ∧
        chunks.map (·.1.label) = L.map (·.2.1) ∧
        LabelsIn fs.next fs'.next (chunks.flatMap (·.2)) ∧
        ∀ e ∈ L, ∃ c ∈ chunks, ChunkOK T call cs Pc Q fs.next e c
  | [], _, fs, ms, fs', ms', h => by
    simp only [List.forIn_nil] at h
    change Except.ok ((PUnit.unit, fs), ms) = _ at h
    cases h
    exact ⟨Nat.le_refl _, [], by simp, rfl, LabelsIn.nil _ _, fun e he => by cases he⟩
  | e :: L, hL, fs, ms, fs'', ms'', h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, fs₂, ms₂, h1, h2⟩ := GenM.bind_ok h
    obtain ⟨k, l, j⟩ := e
    have hj : j < cs.alts.size := hL (k, l, j) (List.mem_cons_self ..)
    simp only [altStep] at h1
    obtain ⟨u, fs₁, ms₁, hs, h1⟩ := GenM.bind_ok h1
    rw [startBlock_run] at hs; cases hs
    rw [dif_pos hj] at h1
    obtain ⟨u', fs₂', ms₂', hg, h1⟩ := GenM.bind_ok h1
    rw [pure_run] at h1; cases h1
    obtain ⟨hn, new, term, more, hb, hl, hsem⟩ := hgen j hj _ _ _ _ hg
    simp only at h2
    obtain ⟨hn', chunks, hb', hlab, hl', hsem'⟩ :=
      chunks_spec gen cs Pc Q hgen L (fun e he => hL e (by simp [he])) _ _ _ _ h2
    refine ⟨Nat.le_trans hn hn', (closeBlock { fs with cur := l, curArgs := [], ops := #[] } new term, more) :: chunks,
      ?_, ?_, ?_, ?_⟩
    · rw [hb', hb]; simp
    · simp [closeBlock, hlab]
    · simp only [List.flatMap_cons]
      exact hl.append hl' (Nat.le_refl _) hn hn'
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨_, List.mem_cons_self .., rfl, rfl, hj, fs.next, Nat.le_refl _, fun bs hres regs m hp f => ?_⟩
        have := hsem bs hres regs m hp f
        simpa [closeBlock] using this
      · obtain ⟨c, hc, h1, h2, hj', ne, hne, hs⟩ := hsem' e he
        exact ⟨c, List.mem_cons_of_mem _ hc, h1, h2, hj', ne, Nat.le_trans hn hne, hs⟩


/-- Task 1: the `cases` branch after the tag computation. -/
theorem casesTail_spec (gen : Code .impure → GenM Unit) (cs : Cases .impure) (tag : String)
    (w : Nat) (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w)
    (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (gen cs.alts[j].getCode) (Pc cs.alts[j].getCode) Q) :
    CTriple ctx T call (casesTail gen cs tag w)
      (fun bs n regs m => ∃ x : BitVec w, regs.int tag w = some (.val x) ∧
        ∃ code, altForTag cs.alts.toList x.toNat = some code ∧ ∀ n', n ≤ n' → Pc code bs n' regs m)
      Q := by
  intro fs ms fs' ms' h
  unfold casesTail at h
  obtain ⟨s, fs1, ms1, hl1, h⟩ := GenM.bind_ok h
  obtain ⟨hfs1, -, hn1, hplan⟩ := plan_spec (ctx := ctx) cs fs.next fs ms s fs1 ms1 rfl hl1
  obtain ⟨ld, fs2, ms2, hfr, h⟩ := GenM.bind_ok h
  rw [fresh_run] at hfr; cases hfr
  obtain ⟨_, fs3, ms3, ht, h⟩ := GenM.bind_ok h
  rw [terminate_run] at ht; cases ht
  obtain ⟨_, fs4, ms4, hloop, h⟩ := GenM.bind_ok h
  rw [← Array.forIn_toList] at hloop
  obtain ⟨hn4, chunks, hb4, hlab4, hl4, hsem4⟩ := chunks_spec gen cs Pc Q hgen s.2.1.toList
    (fun e he => by have := (hplan.idx e he).2; revert this; cases cs.alts[e.2.2]? with
      | none => intro h; cases h
      | some a => intro _; exact (hplan.idx e he).1) _ _ _ _ hloop
  obtain ⟨_, fs5, ms5, hsb, h⟩ := GenM.bind_ok h
  rw [startBlock_run] at hsb; cases hsb
  -- the default block
  have hdef : ∃ dB moreD, fs'.blocks = fs4.blocks.push dB ++ moreD.toArray ∧
      dB.label = "dflt" ++ toString fs1.next ∧ dB.args = [] ∧ fs4.next ≤ fs'.next ∧
      LabelsIn fs4.next fs'.next moreD ∧
      ∀ jd, s.2.2 = some jd → ∃ hjd : jd < cs.alts.size, ∀ bs, Resolves bs moreD → ∀ regs m,
        Pc cs.alts[jd].getCode bs fs4.next regs m → ∀ f,
          OkOrFail (runFrom T call bs f dB.ops.toList dB.term regs m) fun s => Q s.1 s.2 := by
    rcases hd : s.2.2 with _ | jd
    · rw [hd] at h
      simp only at h
      rw [terminate_run] at h; cases h
      exact ⟨{ label := "dflt" ++ toString fs1.next, args := [], ops := #[], term := .unreachable }, [],
        by simp, rfl, rfl, Nat.le_refl _, LabelsIn.nil _ _, fun jd h => by cases h⟩
    · rw [hd] at h
      have hjd : jd < cs.alts.size := by
        have := hplan.dflt; rw [hd] at this; have h3 := this.1; omega
      simp only [dif_pos hjd] at h
      obtain ⟨hn, new, term, more, hb, hl, hsem⟩ := hgen jd hjd _ _ _ _ h
      refine ⟨_, more, hb, rfl, rfl, hn, hl, fun jd' hjd' => ?_⟩
      cases hjd'
      exact ⟨hjd, fun bs hres regs m hp f => by simpa [closeBlock] using hsem bs hres regs m hp f⟩
  obtain ⟨dB, moreD, hbD, hlD, haD, hnD, hlabD, hsemD⟩ := hdef
  have hn3 : fs1.next + 1 ≤ fs4.next := hn4
  refine ⟨Nat.le_trans hn1 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hn3 hnD)),
    [], .switch tag (.i w) ("dflt" ++ toString fs1.next) (s.2.1.toList.map fun (k, l, _) => (k, l)),
    (chunks.flatMap fun c => c.1 :: c.2) ++ dB :: moreD, ?_, ?_, ?_⟩
  · rw [hbD, hb4, hfs1]; simp [closeBlock]
  · -- the labels: plan labels, the default label, the blocks of the alternatives, the default's
    have hheads : LabelsIn fs.next fs1.next (chunks.map (·.1)) :=
      LabelsIn.of_labels (by rw [List.map_map]; exact hlab4) hplan.nodup
        fun l hl => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl; exact hplan.label e he
    have hd1 : LabelsIn fs1.next (fs1.next + 1) [dB] :=
      ⟨by simp, fun b hb => by
        simp only [List.mem_singleton] at hb; subst hb; rw [hlD]
        exact newName_fresh (by simp [DigitFree]) _⟩
    have := ((hheads.append hd1 (Nat.le_refl _) hn1 (Nat.le_succ _)).append
      (hl4.append hlabD (Nat.le_refl _) hn3 hnD) (Nat.le_refl _) (by omega) (by omega))
    refine this.perm ?_
    rw [List.append_assoc, List.singleton_append]
    refine (List.Perm.append_left _ (List.perm_middle.symm)).trans ?_
    rw [← List.append_assoc]
    exact (flat_perm chunks).symm.append_right _
  · intro bs hres regs m hp f
    obtain ⟨x, hx, code, hcode, hpc⟩ := hp
    rw [runFrom_any f (f + 1)]
    have hlk := plan_lookup hplan hcode
    cases hfind : (s.2.1.toList.map (fun (e : Nat × String × Nat) =>
        match e with | (k, l, _) => (k, l))).find? (fun c => BitVec.ofNat w c.1 == x) with
    | some kl =>
      obtain ⟨hmem, hpk⟩ := List.mem_of_find?_eq_some hfind, List.find?_some hfind
      obtain ⟨e, he, hekl⟩ := List.mem_map.mp hmem
      obtain ⟨k, l, j⟩ := e
      simp only at hekl; subst hekl
      have hk : k < 2 ^ w := hw j k (hplan.idx _ he).2
      have hkx : k = x.toNat := by
        have := beq_iff_eq.mp hpk
        rw [← this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
      obtain ⟨c, hc, hcl, hca, hj, ne, hne, hcs⟩ := hsem4 _ he
      have hcode' : cs.alts[j].getCode = code := by
        have := hlk.1 _ he hkx; simp only at this
        rw [Array.getElem?_eq_getElem hj] at this; simpa using this
      obtain ⟨hbl, hres'⟩ := Resolves.of_flat hres hc
      simp only at hcl
      rw [runFrom_switch_to hx (b := c.1) (by rw [hfind]; simp only [Option.map_some, Option.getD_some]; rw [← hcl]; exact hbl) hca]
      refine hcs bs hres' regs m ?_ f
      rw [hcode']; exact hpc ne (Nat.le_trans (Nat.le_trans hn1 (Nat.le_succ _)) hne)
    | none =>
      have hno : ∀ e ∈ s.2.1.toList, e.1 ≠ x.toNat := by
        intro e he hex
        have := List.find?_eq_none.mp hfind (e.1, e.2.1) (List.mem_map.mpr ⟨e, he, rfl⟩)
        apply this
        simp only [beq_iff_eq]; rw [hex, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      obtain ⟨jd, hjd, hcd⟩ := hlk.2 hno
      obtain ⟨hjd', hsd⟩ := hsemD jd hjd
      have hbl : blockOf bs dB.label = some dB := hres dB (List.mem_append_right _ (List.mem_cons_self ..))
      rw [runFrom_switch_to hx (b := dB) (by rw [hfind]; simp only [Option.map_none, Option.getD_none]; rw [← hlD]; exact hbl) haD]
      refine hsd bs (fun b hb => hres b (List.mem_append_right _ (List.mem_cons_of_mem _ hb))) regs m ?_ f
      have : cs.alts[jd].getCode = code := by
        rw [Array.getElem?_eq_getElem hjd'] at hcd; simpa using hcd
      rw [this]; exact hpc _ (by omega)

/-- From the first block through `sc` or `ob` and the tag block to the alternative's block. -/
theorem cases_dispatch_tag {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock} {f : Nat}
    {regs : Regs} {m : MemoryState} {p : String} {n k : Nat} {P : Pointer} {tagB : MBlock}
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    (hp : regs p = some (.addr (.val P))) (hold : OldName n p) (htag : TagAt m P.address.toNat k)
    (hsc : blockOf bs (nm "sc" (n + 4)) = some (scBlock n))
    (hob : blockOf bs (nm "ob" (n + 5)) = some (obBlock p n))
    (htg : blockOf bs (nm "tag" (n + 6)) = some tagB)
    (hargs : tagB.args = [(nm "t" (n + 11), .i 64)]) :
    ∃ regs', AgreeBelow n regs regs' ∧ regs' (nm "t" (n + 11)) = some (.int 64 (.val (BitVec.ofNat 64 k))) ∧
      runFrom T call bs (f + 2) (tagOps p n)
          (.condBr (nm "v" (n + 3)) (nm "sc" (n + 4)) [] (nm "ob" (n + 5)) []) regs m =
        runFrom T call bs f tagB.ops.toList tagB.term regs' m := by
  have hex := tagOps_exec (T := T) (call := call) (m := m) (n := n) hp
  set_option linter.unusedVariables false in
  have hag := tagRegs_agree (regs := regs) (n := n) (a := P.address.toBitVec)
  have hlt := P.address.toNat_lt
  rcases htag with ⟨hk, hq⟩ | ⟨hq2, hq0, hsa⟩
  · -- a box word: the low bit is 1
    have hodd : (P.address.toBitVec &&& 1#64) = 1#64 := and_one_eq.mpr (by
      simp only [UInt64.toNat_toBitVec]; rw [hq, boxWord]; omega)
    let r1 := tagRegs regs n P.address.toBitVec
    let x := P.address.toBitVec >>> (1#64)
    let r2 := r1.set (nm "v" (n + 7)) (.int 64 (.val x))
    let r3 := r2.set (nm "t" (n + 11)) (.int 64 (.val x))
    have hxk : x = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      have hx : x.toNat = P.address.toNat / 2 := by
        simp only [x]
        rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
        simp [Nat.shiftRight_eq_div_pow]
      rw [BitVec.toNat_ofNat, hx, hq, boxWord]
      omega
    refine ⟨r3, ?_, by simp [r3, hxk], ?_⟩
    · exact (hag.trans (AgreeBelow.set digitFree_v (by omega) _)).trans
        (AgreeBelow.set digitFree_t (by omega) _)
    have e1 : execOps T call (scBlock n).ops.toList (r1, m) = .ok (r2, m) := by
      have h1 : nm "v" n ≠ nm "c" (n + 1) := nm_ne digitFree_v digitFree_c (by omega)
      have h2 : nm "c" (n + 1) ≠ nm "v" (n + 2) := nm_ne digitFree_c digitFree_v (by omega)
      have h3 : nm "v" n ≠ nm "v" (n + 2) := nm_ne digitFree_v digitFree_v (by omega)
      have h4 : nm "c" (n + 1) ≠ nm "v" (n + 3) := nm_ne digitFree_c digitFree_v (by omega)
      have h5 : nm "v" n ≠ nm "v" (n + 3) := nm_ne digitFree_v digitFree_v (by omega)
      simp only [scBlock, r1, r2, x, tagRegs, execOps_cons, execOps_nil, execOp, Regs.int,
        Regs.set_other _ _ h1, Regs.set_other _ _ h2, Regs.set_other _ _ h3, Regs.set_other _ _ h4,
        Regs.set_other _ _ h5, Regs.set_same, dite_true, binopSem, LLVM.Int.lshr, Id.run,
        ofInt_one_64, Interp.bind_ok, List.toList_toArray]
      simp
    rw [runFrom_condBr hex (bit := 1) (by simp [tagRegs, ofInt_one_64, hodd])
      (b := scBlock n) (regs₂ := r1) ⟨by simpa using hsc, rfl⟩]
    show runFrom T call bs (f + 1) (scBlock n).ops.toList
      (.br (nm "tag" (n + 6)) [(nm "v" (n + 7), .i 64)]) r1 m = _
    rw [runFrom_br e1 (vs := [.int 64 (.val x)]) (b := tagB) (regs₂ := r3)
      (by simp only [List.mapM_cons, List.mapM_nil, r2, Regs.set_same]; rfl) ⟨htg, by rw [hargs]; rfl⟩]
  · -- an object: the low bit is 0, the tag is the header byte 7
    have hk8 : k < 2 ^ 8 := by have := hsa.1; simpa using this
    have hb7 : P.address.toNat + 7 < 2 ^ 64 := by have := hsa.2.1.lt; simp at this; omega
    have heven : ¬ (P.address.toBitVec &&& 1#64) = 1#64 := fun h => by
      have := and_one_eq.mp h; simp only [UInt64.toNat_toBitVec] at this; omega
    let r1 := tagRegs regs n P.address.toBitVec
    let y : BitVec 64 := (BitVec.ofNat 8 k).zeroExtend 64
    let r2 := ((r1.set (nm "a" (n + 8)) (.addr (.val (gepPtr P ((7 : Nat) : Int))))).set
      (nm "v" (n + 9)) (.int 8 (.val (BitVec.ofNat 8 k)))).set (nm "v" (n + 10)) (.int 64 (.val y))
    let r3 := r2.set (nm "t" (n + 11)) (.int 64 (.val y))
    have hyk : y = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [y, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth]
      omega
    refine ⟨r3, ?_, by simp [r3, hyk], ?_⟩
    · exact (((hag.trans (AgreeBelow.set digitFree_a (by omega) _)).trans
        (AgreeBelow.set digitFree_v (by omega) _)).trans (AgreeBelow.set digitFree_v (by omega) _)).trans
        (AgreeBelow.set digitFree_t (by omega) _)
    have hr1p : r1 p = some (.addr (.val P)) := by rw [← hp]; exact hag p hold
    have e1 : execOps T call (obBlock p n).ops.toList (r1, m) = .ok (r2, m) := by
      have h1 : nm "v" (n + 9) ≠ nm "a" (n + 8) := nm_ne digitFree_v digitFree_a (by omega)
      have hload : m.llvmLoad (gepPtr P ((7 : Nat) : Int)) (T (.i 8)) =
          .ok (.int 8 (.val (BitVec.ofNat 8 k))) := by
        rw [gepPtr_eq hb7]; exact llvmLoad_i8_of_scalarAt hsa (by omega) hT8
      simp only [obBlock, List.toList_toArray, execOps_cons, execOps_nil, execOp, hr1p, gepSem_val,
        Interp.bind_ok, Regs.set_same, hload]
      simp only [Interp.pure_eq, Interp.bind_ok, execOps_cons, execOps_nil, execOp, Regs.set_same,
        castSem, LLVM.Int.zext, Id.run]
      simp only [Nat.lt_irrefl, and_self, Nat.reduceLT, dite_true, Bool.false_and, Bool.false_eq_true, ite_false,
        Interp.bind_ok, r2, y]
      rfl
    have hb0 : BitVec.ofBool (P.address.toBitVec &&& 1#64 == 1#64) = 0#1 := by
      have : (P.address.toBitVec &&& 1#64 == 1#64) = false := by simpa using heven
      rw [this]; rfl
    rw [runFrom_condBr hex (bit := 0) (by simp [tagRegs, ofInt_one_64, hb0])
      (b := obBlock p n) (regs₂ := r1) ⟨by simpa using hob, rfl⟩]
    show runFrom T call bs (f + 1) (obBlock p n).ops.toList
      (.br (nm "tag" (n + 6)) [(nm "v" (n + 10), .i 64)]) r1 m = _
    rw [runFrom_br e1 (vs := [.int 64 (.val y)]) (b := tagB) (regs₂ := r3)
      (by simp only [List.mapM_cons, List.mapM_nil, r2, Regs.set_same]; rfl) ⟨htg, by rw [hargs]; rfl⟩]

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- Task 1, object discriminant: the tag computation, the switch, the alternatives. -/
theorem objCases_spec (gen : Code .impure → GenM Unit) (cs : Cases .impure) (p : String)
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (gen cs.alts[j].getCode) (Pc cs.alts[j].getCode) Q)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩) :
    CTriple ctx T call (objTag p >>= fun tg => casesTail gen cs tg 64)
      (fun bs n regs m => ∃ P, regs p = some (.addr (.val P)) ∧ OldName n p ∧ ∃ k,
        TagAt m P.address.toNat k ∧ ∃ code, altForTag cs.alts.toList k = some code ∧
        ∀ n' regs', n ≤ n' → AgreeBelow n regs regs' → Pc code bs n' regs' m) Q := by
  intro fs ms fs' ms' h
  obtain ⟨tg, fsT, msT, hT, h⟩ := GenM.bind_ok h
  rw [objTag_run] at hT; cases hT
  obtain ⟨hn, new, term, more, hb, hl, hsem⟩ :=
    casesTail_spec gen cs (nm "t" (fs.next + 11)) 64 hw Pc Q hgen _ _ _ _ h
  let tagB := closeBlock (objTagState p fs) new term
  refine ⟨by simp only [objTagState] at hn; omega, tagOps p fs.next,
    .condBr (nm "v" (fs.next + 3)) (nm "sc" (fs.next + 4)) [] (nm "ob" (fs.next + 5)) [],
    [scBlock fs.next, obBlock p fs.next, tagB] ++ more, ?_, ?_, ?_⟩
  · rw [hb]; simp [objTagState, closeBlock, tagB, scBlock, obBlock]
  · have hn' : fs.next + 12 ≤ fs'.next := hn
    have h3 : LabelsIn fs.next (fs.next + 12) [scBlock fs.next, obBlock p fs.next, tagB] := by
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, scBlock, obBlock, tagB, closeBlock, objTagState]
        have e1 := nm_ne (i := fs.next + 4) (j := fs.next + 5) digitFree_sc digitFree_ob (by omega)
        have e2 := nm_ne (i := fs.next + 4) (j := fs.next + 6) digitFree_sc digitFree_tag (by omega)
        have e3 := nm_ne (i := fs.next + 5) (j := fs.next + 6) digitFree_ob digitFree_tag (by omega)
        simp [e1, e2, e3]
      · intro b hb'
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb'
        rcases hb' with rfl | rfl | rfl
        · exact ⟨"sc", fs.next + 4, digitFree_sc, by omega, by omega, rfl⟩
        · exact ⟨"ob", fs.next + 5, digitFree_ob, by omega, by omega, rfl⟩
        · exact ⟨"tag", fs.next + 6, digitFree_tag, by omega, by omega, rfl⟩
    exact h3.append hl (Nat.le_refl _) (by omega) hn'
  · intro bs hres regs m hp f
    obtain ⟨P, hpP, hold, k, htag, code, hcode, hpc⟩ := hp
    rw [runFrom_any f (f + 2)]
    · have hsc := hres (scBlock fs.next) (by simp)
      have hob := hres (obBlock p fs.next) (by simp)
      have htg := hres tagB (by simp)
      obtain ⟨r3, hag, hr3, heq⟩ := cases_dispatch_tag (f := f) hT8 hpP hold htag hsc hob htg rfl
      have hops : tagB.ops.toList = new := by simp [tagB, closeBlock, objTagState]
      have hterm : tagB.term = term := rfl
      rw [heq, hops, hterm]
      refine hsem bs (fun b hb' => hres b (by simp [hb'])) r3 m ⟨BitVec.ofNat 64 k, Regs.int_of hr3,
        code, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag.lt]; exact hcode,
        fun n' hn' => hpc n' r3 (by simp only [objTagState] at hn'; omega) hag⟩ f
      |>.mono fun s h => h

/-- **The structure of the generator's output for every code**, from that of runs with fuel. -/
theorem genCode_struct (Q : RuntimeValue → MemoryState → Prop) (env : Compiler.Env) (c : Code .impure) :
    CTriple ctx T call (genCode env c) (fun _ _ _ _ => False) Q := by
  intro fs ms fs' ms' hr
  obtain ⟨h1, new, term, more, h2, h3, -⟩ :=
    PureVeir.Proof.genCode_struct (T := T) (call := call) Q env c fs ms fs' ms' hr
  exact ⟨h1, new, term, more, h2, h3, fun _ _ _ _ h => h.elim⟩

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
end PureVeir.Proof.RcRet
