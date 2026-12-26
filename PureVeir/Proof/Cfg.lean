module

public import PureVeir.Proof.SimDeclCases
import all Veir.Interpreter.Memory

/-!
# Generators that emit several blocks

`CTriple ctx T call g P Q`: every successful run of the generator `g` closes the current block
with operations `new` and a terminator `term`, and appends further blocks `more`, whose labels
are pairwise distinct names made during the run (`LabelsIn`). For every block list `bs` in which
the labels of `more` resolve to these blocks (`Resolves`), and registers and memory satisfying
`P bs` at the counter before the run, `runFrom` from `new` and `term` fails or ends in a value
and memory satisfying `Q`, at every fuel. The precondition depends on `bs`, so that it can state
what the blocks of enclosing constructs do (join points, the loop header of self tail calls).

`RetTriple` (the straight-line simulation development, one block closed by `return`) is the special case `more = []`
(`CTriple.ofRet`); `CTriple.bind` prefixes a `Triple` (operations in the current block).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The block that `terminate term` appends after the operations `new`. -/
def closeBlock (fs : FnState) (new : List MOp) (term : MTerm) : MBlock :=
  { label := fs.cur, args := fs.curArgs, ops := fs.ops ++ new.toArray, term }

/-- `s` is a name made at a counter in `[n, n')`. -/
def NewName (n n' : Nat) (s : String) : Prop :=
  ∃ p k, DigitFree p ∧ n ≤ k ∧ k < n' ∧ s = p ++ toString k

/-- The labels of the blocks `bs` are pairwise distinct names made in `[n, n')`. -/
def LabelsIn (n n' : Nat) (bs : List MBlock) : Prop :=
  (bs.map (·.label)).Nodup ∧ ∀ b ∈ bs, NewName n n' b.label

/-- The labels of the blocks `more` resolve in `bs` to these blocks. -/
def Resolves (bs more : List MBlock) : Prop := ∀ b ∈ more, blockOf bs b.label = some b

def CTriple (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (g : GenM Unit)
    (P : List MBlock → Nat → Regs → MemoryState → Prop) (Q : RuntimeValue → MemoryState → Prop) :
    Prop :=
  ∀ fs ms fs' ms', g ctx fs ms = .ok (((), fs'), ms') →
    fs.next ≤ fs'.next ∧ ∃ new term more,
      fs'.blocks = (fs.blocks.push (closeBlock fs new term)) ++ more.toArray ∧
      LabelsIn fs.next fs'.next more ∧
      ∀ bs, Resolves bs more → ∀ regs m, P bs fs.next regs m → ∀ f,
        OkOrFail (runFrom T call bs f new term regs m) fun s => Q s.1 s.2

/-! ## Names and labels -/

theorem NewName.mono {n₁ n₂ n₁' n₂' : Nat} {s : String} (h : NewName n₁ n₂ s) (h1 : n₁' ≤ n₁)
    (h2 : n₂ ≤ n₂') : NewName n₁' n₂' s := by
  obtain ⟨p, k, hp, hk1, hk2, rfl⟩ := h
  exact ⟨p, k, hp, by omega, by omega, rfl⟩

theorem NewName.ne {n₁ n₂ n₃ n₄ : Nat} {s t : String} (hs : NewName n₁ n₂ s) (ht : NewName n₃ n₄ t)
    (h : n₂ ≤ n₃) : s ≠ t := by
  obtain ⟨p, k, hp, -, hk, rfl⟩ := hs
  obtain ⟨q, j, hq, hj, -, rfl⟩ := ht
  intro e; have := fresh_ne hp hq e; omega

theorem newName_fresh {q : String} (hq : DigitFree q) (n : Nat) : NewName n (n + 1) (q ++ toString n) :=
  ⟨q, n, hq, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩

theorem LabelsIn.nil (n n' : Nat) : LabelsIn n n' [] := ⟨List.nodup_nil, fun _ h => by cases h⟩

theorem LabelsIn.mono {n₁ n₂ n₁' n₂' : Nat} {bs : List MBlock} (h : LabelsIn n₁ n₂ bs)
    (h1 : n₁' ≤ n₁) (h2 : n₂ ≤ n₂') : LabelsIn n₁' n₂' bs :=
  ⟨h.1, fun b hb => (h.2 b hb).mono h1 h2⟩

theorem LabelsIn.append {n₁ n₂ n₃ n₄ : Nat} {as bs : List MBlock} (ha : LabelsIn n₁ n₂ as)
    (hb : LabelsIn n₃ n₄ bs) (h23 : n₂ ≤ n₃) (h12 : n₁ ≤ n₂) (h34 : n₃ ≤ n₄) :
    LabelsIn n₁ n₄ (as ++ bs) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨ha.1, hb.1, ?_⟩
    intro x hx y hy
    obtain ⟨a, haa, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hbb, rfl⟩ := List.mem_map.mp hy
    exact (ha.2 a haa).ne (hb.2 b hbb) h23
  · intro b hmem
    rcases List.mem_append.mp hmem with hb' | hb'
    · exact (ha.2 b hb').mono (Nat.le_refl _) (by omega)
    · exact (hb.2 b hb').mono (by omega) (Nat.le_refl _)

theorem LabelsIn.cons {n₁ n₂ : Nat} {b : MBlock} {bs : List MBlock} (hb : NewName n₁ n₂ b.label)
    (hbs : LabelsIn n₁ n₂ bs) (hn : ∀ c ∈ bs, c.label ≠ b.label) : LabelsIn n₁ n₂ (b :: bs) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, hbs.1⟩
    obtain ⟨c, hc, e⟩ := List.mem_map.mp h
    exact hn c hc e
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hb
    · exact hbs.2 c hc'

theorem Resolves.append_left {bs as cs : List MBlock} (h : Resolves bs (as ++ cs)) : Resolves bs as :=
  fun b hb => h b (List.mem_append_left _ hb)

theorem Resolves.append_right {bs as cs : List MBlock} (h : Resolves bs (as ++ cs)) :
    Resolves bs cs :=
  fun b hb => h b (List.mem_append_right _ hb)

theorem Resolves.cons {bs : List MBlock} {b : MBlock} {cs : List MBlock} (h : Resolves bs (b :: cs)) :
    blockOf bs b.label = some b ∧ Resolves bs cs :=
  ⟨h b (by simp), fun c hc => h c (by simp [hc])⟩

/-- Every block of a list with distinct labels resolves in it. -/
theorem resolves_of_nodup {bs : List MBlock} (h : (bs.map (·.label)).Nodup) : Resolves bs bs := by
  intro b hb
  induction bs with
  | nil => cases hb
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    simp only [blockOf, List.find?_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · simp
    · have hne : (c.label == b.label) = false := by
        rw [beq_eq_false_iff_ne]
        intro e; exact h.1 (List.mem_map.mpr ⟨b, hb, e.symm⟩)
      rw [hne]; exact ih h.2 hb

/-! ## `runFrom` -/

theorem runFrom_append (bs : List MBlock) (f : Nat) (ops₁ ops₂ : List MOp) (term : MTerm)
    (regs : Regs) (m : MemoryState) :
    runFrom T call bs (f + 1) (ops₁ ++ ops₂) term regs m =
      (execOps T call ops₁ (regs, m) >>= fun s => runFrom T call bs (f + 1) ops₂ term s.1 s.2) := by
  simp only [runFrom, execOps_append, Interp.bind_assoc']

theorem OkOrFail.fail0 {γ : Type} {Q : γ → Prop} : OkOrFail (.fail none : Interp γ) Q :=
  .inl ⟨none, rfl⟩

theorem runFrom_zero (bs : List MBlock) (ops : List MOp) (term : MTerm) (regs : Regs)
    (m : MemoryState) : runFrom T call bs 0 ops term regs m = .fail none := rfl

/-! ## Rules -/

theorem closeBlock_inj {fs : FnState} {new new' : List MOp} {term term' : MTerm}
    {more more' : List MBlock}
    (h : (fs.blocks.push (closeBlock fs new term)) ++ more.toArray =
      (fs.blocks.push (closeBlock fs new' term')) ++ more'.toArray) :
    new = new' ∧ term = term' ∧ more = more' := by
  have h1 := congrArg Array.toList h
  simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append,
    List.append_cancel_left_eq, List.cons.injEq, closeBlock, MBlock.mk.injEq, true_and] at h1
  obtain ⟨⟨hops, hterm⟩, hmore⟩ := h1
  have := congrArg Array.toList hops
  simp only [Array.toList_append, List.append_cancel_left_eq] at this
  refine ⟨by simpa using this, hterm, ?_⟩
  simpa using hmore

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
  cases f with
  | zero => exact OkOrFail.fail0
  | succ f =>
    have := runFrom_append (T := T) (call := call) bs f new [] (.ret (v, ty)) regs m
    rw [List.append_nil] at this
    rw [this]
    refine (hs regs m hp).bind fun s ⟨rv, h1, h2⟩ => ?_
    simp only [runFrom, execOps_nil, Interp.bind_ok, h1]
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
      cases f with
      | zero => exact OkOrFail.fail0
      | succ f =>
        rw [runFrom_append]
        exact (hs1 regs m hp).bind fun s hq => hs2 bs hres s.1 s.2 hq (f + 1)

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

/-! ## The `cases` branch of the emitter -/

/-- The state of the first loop: constructor tags seen, the alternatives `(tag, label, index)`,
    the index of the default alternative. -/
abbrev PlanSt := Array Nat × Array (Nat × String × Nat) × Option Nat

/-- The body of the first loop of the `cases` branch. -/
def planBody (cs : Cases .impure) (j : Nat) (_h : j ∈ [:cs.alts.size]) (s : PlanSt) :
    GenM (ForInStep PlanSt) :=
  have seen := s.fst
  have s := s.snd
  have alts := s.fst
  have dflt := s.snd
  match cs.alts[j] with
  | Alt.ctorAlt i _ _ =>
    if (!seen.contains i.cidx) = true then
      have seen := seen.push i.cidx
      do
      let l ← fresh "alt"
      have alts : Array (Nat × String × Nat) := alts.push (i.cidx, l, j)
      pure (ForInStep.yield (seen, alts, dflt))
    else pure (ForInStep.yield (seen, alts, dflt))
  | Alt.default _ =>
    if dflt.isNone = true then
      have dflt := some j
      pure (ForInStep.yield (seen, alts, dflt))
    else pure (ForInStep.yield (seen, alts, dflt))
  | Alt.alt .. => do
    throwU "cases alternative `alt` (pure phase)"
    pure (ForInStep.yield (seen, alts, dflt))

/-- The body of the second loop: the block of an alternative. -/
def altStep (gen : Code .impure → GenM Unit) (cs : Cases .impure) (x : Nat × String × Nat)
    (_ : PUnit) : GenM (ForInStep PUnit) :=
  match x with
  | (_, l, j) => do
    startBlock l []
    if h : j < cs.alts.size then do
        gen cs.alts[j].getCode
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit)

/-- The `cases` branch after the tag: the switch, the alternatives, the default. -/
def casesTail (gen : Code .impure → GenM Unit) (cs : Cases .impure) (tag : String) (w : Nat) :
    GenM Unit := do
  let s ← forIn' [:cs.alts.size] ((#[] : Array Nat), (#[] : Array (Nat × String × Nat)),
    (none : Option Nat)) (planBody cs)
  let ld ← fresh "dflt"
  terminate (.switch tag (.i w) ld (s.2.1.toList.map fun (k, l, _) => (k, l)))
  forIn s.2.1 PUnit.unit (altStep gen cs)
  startBlock ld []
  match s.2.2 with
  | some j => if h : j < cs.alts.size then gen cs.alts[j].getCode else pure ()
  | none => terminate .unreachable

/-- The `cases` branch after the bit test: the branch on the low bit
    (`bitDispatch`), the alternatives, the default. -/
def casesBit (gen : Code .impure → GenM Unit) (cs : Cases .impure) (r : String × String × String)
    (K : Option Nat) : GenM Unit := do
  let s ← forIn' [:cs.alts.size] ((#[] : Array Nat), (#[] : Array (Nat × String × Nat)),
    (none : Option Nat)) (planBody cs)
  let ld ← bitDispatch r K s.2.1.toList s.2.2
  forIn s.2.1 PUnit.unit (altStep gen cs)
  startBlock ld []
  match s.2.2 with
  | some j => if h : j < cs.alts.size then gen cs.alts[j].getCode else pure ()
  | none => terminate .unreachable

/-- The `cases` branch of the emitter for both values of the flag `bit`. -/
theorem genCode_casesB (env : Compiler.Env) (cs : Cases .impure) (bit : Bool) :
    genCode env (.cases cs) bit = (env.var cs.discr >>= fun xt => match xt.2 with
      | .u w => casesTail (fun c => genCode env c bit) cs xt.1 w
      | .obj => match bitPlanIf bit .obj cs with
        | none => objTag xt.1 >>= fun tg => casesTail (fun c => genCode env c bit) cs tg 64
        | some K => bitTest xt.1 >>= fun r => casesBit (fun c => genCode env c bit) cs r K) := by
  rw [genCode]
  congr 1

theorem genCode_cases (env : Compiler.Env) (cs : Cases .impure) :
    genCode env (.cases cs) = (env.var cs.discr >>= fun xt => match xt.2 with
      | .u w => casesTail (fun c => genCode env c) cs xt.1 w
      | .obj => objTag xt.1 >>= fun tg => casesTail (fun c => genCode env c) cs tg 64) :=
  genCode_casesB env cs false

end PureVeir.Proof
