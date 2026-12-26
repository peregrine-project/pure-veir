module

public import PureVeir.Proof.DivCases.TripleS
public import PureVeir.Proof.SimLinkBlocks

/-!
# The dual of `CTriple`: block tails from which the model does not return

pure-veir's `CTriple` (`Cfg.lean`) states that the blocks a generator emits, run from a state of
the precondition, fail or return in the postcondition (`OkOrFail` of `runFrom` at every block
fuel). Its divergence counterpart states that they do not return: the model's operations reach a
direct call on which the oracle diverges or fails, or they return and the terminator branches to a
block from which, again, the model does not return. Block fuel plays no part; the statement is a
greatest invariant of block tails.

* `RunsToDivCall T call ops s`: the operations `ops` return one by one until a direct call on
  which the oracle diverges or fails, or until an `addressof` of a symbol without a global
  (lean-to-lambdabox's `ExecDivAtCall`);
* `TailNoReturn T call bs G MI`: from every tail `(ops, term, regs, m)` of `MI`, the operations
  run to such a call, or they return and the terminator branches to a block of `bs` whose tail,
  with the arguments bound, is in `MI` or in the tails `G`;
* `DivTailG T call bs G`: the tails in some such invariant (parametrised coinduction: `G` holds
  the tails assumed, such as the loop header of the self tail calls); `DivTail := DivTailG ∅`;
  `DivTailG.of_step` is the coinduction rule and `DivTailG.accum` the accumulation rule (tails
  that do not return up to themselves do not return); `DivTailG.prefix`, `DivTailG.divCall`,
  `DivTailG.branch` are the rules for a prefix of operations (`RunsC`, the triples of
  `TripleS.lean`), a diverging direct call and a branch;
* `CTripleD ctx T call G g P`: every successful run of `g` closes the current block with
  operations `new` and a terminator `term` and appends blocks `more`; in every block list `bs` in
  which `more` resolves, a state of `P` gives `DivTailG (G bs)` of `(new, term)`.
  `CTripleD.bind` prefixes a `TripleS` (as `CTriple.bind` prefixes a `Triple`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **The operations return one by one until a direct call on which the oracle diverges or
fails.** -/
def RunsToDivCall (T : MTy → TypeAttr) (call : CallOracle) :
    List MOp → Regs × MemoryState → Prop
  | [], _ => False
  | mop :: ops, (regs, m) =>
      ((∃ r rty f args vs, mop = .call r rty f args ∧ args.mapM (fun a => regs a.1) = some vs ∧
        DivOrFailI (call (sym f) vs.toArray m)) ∨
        ∃ r sy, mop = .addressof r sy ∧ m.pointerToGlobal (sym sy) = none) ∨
      ∃ s', execOp T call mop (regs, m) = .ok s' ∧ RunsToDivCall T call ops s'

/-- A set of block tails: operations, terminator, registers, memory. -/
abbrev TailSet := List MOp → MTerm → Regs → MemoryState → Prop

/-- **An invariant of block tails from which the model does not return, up to the tails `G`**:
from every tail of `MI`, the operations run to a direct call on which the oracle diverges or
fails, or they return and the terminator branches to a block of `bs` whose tail, with the
arguments bound, is in `MI` or in `G`. -/
def TailNoReturn (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock) (G MI : TailSet) :
    Prop :=
  ∀ ops term regs m, MI ops term regs m →
    RunsToDivCall T call ops (regs, m) ∨
      ∃ regs1 m1 l' args vs b' regs2, execOps T call ops (regs, m) = .ok (regs1, m1) ∧
        termExit regs1 term = .ok (.inr (l', args)) ∧ args.mapM (fun a => regs1 a.1) = some vs ∧
        blockOf bs l' = some b' ∧ bindInto regs1 b'.args vs = some regs2 ∧
        (MI b'.ops.toList b'.term regs2 m1 ∨ G b'.ops.toList b'.term regs2 m1)

/-- **The block tail `(ops, term)` from `(regs, m)` does not return, up to `G`** (parametrised
coinduction): it lies in an invariant of `TailNoReturn` up to `G`. -/
def DivTailG (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock) (G : TailSet)
    (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState) : Prop :=
  ∃ MI, TailNoReturn T call bs G MI ∧ MI ops term regs m

/-- **The block tail `(ops, term)` from `(regs, m)` does not return**: `DivTailG` up to no tail. -/
abbrev DivTail (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock) : TailSet :=
  DivTailG T call bs fun _ _ _ _ => False

variable {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock} {G : TailSet}

/-- `DivTailG G` is an invariant up to `G`. -/
theorem tailNoReturn_divTailG : TailNoReturn T call bs G (DivTailG T call bs G) := by
  rintro ops term regs m ⟨MI, hMI, hmi⟩
  rcases hMI ops term regs m hmi with h | ⟨regs1, m1, l', args, vs, b', regs2, h1, h2, h3, h4, h5, h6⟩
  · exact .inl h
  · refine .inr ⟨regs1, m1, l', args, vs, b', regs2, h1, h2, h3, h4, h5, ?_⟩
    rcases h6 with h6 | h6
    · exact .inl ⟨MI, hMI, h6⟩
    · exact .inr h6

/-- **Coinduction for `DivTailG`**: one step of the model to a tail that does not return up to
`G`, or to a tail of `G`. -/
theorem DivTailG.of_step {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState}
    (h : RunsToDivCall T call ops (regs, m) ∨
      ∃ regs1 m1 l' args vs b' regs2, execOps T call ops (regs, m) = .ok (regs1, m1) ∧
        termExit regs1 term = .ok (.inr (l', args)) ∧ args.mapM (fun a => regs1 a.1) = some vs ∧
        blockOf bs l' = some b' ∧ bindInto regs1 b'.args vs = some regs2 ∧
        (DivTailG T call bs G b'.ops.toList b'.term regs2 m1 ∨ G b'.ops.toList b'.term regs2 m1)) :
    DivTailG T call bs G ops term regs m := by
  refine ⟨fun o t r k => (o = ops ∧ t = term ∧ r = regs ∧ k = m) ∨ DivTailG T call bs G o t r k,
    ?_, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
  rintro o t r k (⟨rfl, rfl, rfl, rfl⟩ | hd)
  · rcases h with h | ⟨regs1, m1, l', args, vs, b', regs2, h1, h2, h3, h4, h5, h6⟩
    · exact .inl h
    · refine .inr ⟨regs1, m1, l', args, vs, b', regs2, h1, h2, h3, h4, h5, ?_⟩
      rcases h6 with h6 | h6
      · exact .inl (.inr h6)
      · exact .inr h6
  · rcases tailNoReturn_divTailG o t r k hd with h | ⟨regs1, m1, l', args, vs, b', regs2, h1, h2, h3,
      h4, h5, h6⟩
    · exact .inl h
    · refine .inr ⟨regs1, m1, l', args, vs, b', regs2, h1, h2, h3, h4, h5, ?_⟩
      rcases h6 with h6 | h6
      · exact .inl (.inr h6)
      · exact .inr h6

/-- More tails in `G`. -/
theorem DivTailG.mono {G' : TailSet} (hG : ∀ o t r k, G o t r k → G' o t r k) {ops : List MOp}
    {term : MTerm} {regs : Regs} {m : MemoryState} (h : DivTailG T call bs G ops term regs m) :
    DivTailG T call bs G' ops term regs m := by
  obtain ⟨MI, hMI, hmi⟩ := h
  refine ⟨MI, fun o t r k hm => ?_, hmi⟩
  rcases hMI o t r k hm with h | ⟨regs1, m1, l', args, vs, b', regs2, h1, h2, h3, h4, h5, h6⟩
  · exact .inl h
  · refine .inr ⟨regs1, m1, l', args, vs, b', regs2, h1, h2, h3, h4, h5, ?_⟩
    rcases h6 with h6 | h6
    · exact .inl h6
    · exact .inr (hG _ _ _ _ h6)

/-- **Accumulation**: tails `X` that do not return up to `X` do not return. -/
theorem DivTailG.accum {X : TailSet} (hX : ∀ o t r k, X o t r k → DivTailG T call bs X o t r k)
    {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState}
    (h : DivTailG T call bs X ops term regs m) : DivTail T call bs ops term regs m := by
  refine ⟨DivTailG T call bs X, fun o t r k hm => ?_, h⟩
  rcases tailNoReturn_divTailG o t r k hm with h | ⟨regs1, m1, l', args, vs, b', regs2, h1, h2, h3, h4,
    h5, h6⟩
  · exact .inl h
  · refine .inr ⟨regs1, m1, l', args, vs, b', regs2, h1, h2, h3, h4, h5, .inl ?_⟩
    rcases h6 with h6 | h6
    · exact h6
    · exact hX _ _ _ _ h6

/-- A diverging direct call at the head of the tail. -/
theorem DivTailG.divCall {r : String} {rty : MTy} {f : String} {args : List MArg} {ops : List MOp}
    {term : MTerm} {regs : Regs} {m : MemoryState} {vs : List RuntimeValue}
    (hvs : args.mapM (fun a => regs a.1) = some vs) (hd : DivOrFailI (call (sym f) vs.toArray m)) :
    DivTailG T call bs G (.call r rty f args :: ops) term regs m :=
  DivTailG.of_step (.inl (.inl (.inl ⟨r, rty, f, args, vs, rfl, hvs, hd⟩)))

/-- An `addressof` of a symbol without a global at the head of the tail. -/
theorem DivTailG.addrNone {r sy : String} {ops : List MOp} {term : MTerm} {regs : Regs}
    {m : MemoryState} (hg : m.pointerToGlobal (sym sy) = none) :
    DivTailG T call bs G (.addressof r sy :: ops) term regs m :=
  DivTailG.of_step (.inl (.inl (.inr ⟨r, sy, rfl, hg⟩)))

/-- A branch, after operations that return, to a block whose tail does not return up to `G` or
lies in `G`. -/
theorem DivTailG.branch {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState}
    {regs1 : Regs} {m1 : MemoryState} {l' : String} {args : List MArg} {vs : List RuntimeValue}
    {b' : MBlock} {regs2 : Regs}
    (h1 : execOps T call ops (regs, m) = .ok (regs1, m1))
    (h2 : termExit regs1 term = .ok (.inr (l', args)))
    (h3 : args.mapM (fun a => regs1 a.1) = some vs) (h4 : blockOf bs l' = some b')
    (h5 : bindInto regs1 b'.args vs = some regs2)
    (h6 : DivTailG T call bs G b'.ops.toList b'.term regs2 m1 ∨ G b'.ops.toList b'.term regs2 m1) :
    DivTailG T call bs G ops term regs m :=
  DivTailG.of_step (.inr ⟨regs1, m1, l', args, vs, b', regs2, h1, h2, h3, h4, h5, h6⟩)

/-- One operation that returns, before a tail that does not return. -/
theorem DivTailG.cons {o : MOp} {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState}
    {s' : Regs × MemoryState} (he : execOp T call o (regs, m) = .ok s')
    (h : DivTailG T call bs G ops term s'.1 s'.2) : DivTailG T call bs G (o :: ops) term regs m := by
  apply DivTailG.of_step
  rcases tailNoReturn_divTailG ops term s'.1 s'.2 h with h | ⟨regs1, m1, l', args, vs, b', regs2, h1,
    h2, h3, h4, h5, h6⟩
  · exact .inl (.inr ⟨s', he, h⟩)
  · refine .inr ⟨regs1, m1, l', args, vs, b', regs2, ?_, h2, h3, h4, h5, h6⟩
    rw [execOps_cons, he]; exact h1

/-- A direct call at the head of the tail whose oracle diverges or fails. -/
theorem DivTailG.callFails {o : MOp} {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState}
    (h : CallFails call o (regs, m)) : DivTailG T call bs G (o :: ops) term regs m := by
  match o, h with
  | .call r rty f args, ⟨vs, hvs, hd⟩ => exact DivTailG.divCall hvs hd
  | .addressof r sy, hg => exact DivTailG.addrNone hg

/-- **A prefix of operations that returns, or diverges or fails at a direct call** (`RunsC`),
before a tail that does not return. -/
theorem DivTailG.prefix :
    ∀ {pre ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState},
      RunsC T call pre (regs, m) (fun s => DivTailG T call bs G ops term s.1 s.2) →
        DivTailG T call bs G (pre ++ ops) term regs m
  | [], _, _, _, _, h => h
  | o :: pre, ops, term, regs, m, h => by
    rcases h with h | ⟨s', he, h⟩
    · exact DivTailG.callFails h
    · exact DivTailG.cons he (DivTailG.prefix h)

/-! ## Generators -/

variable {ctx : FnCtx} {G : List MBlock → TailSet}

/-- **The dual of `CTriple`**: every successful run of `g` closes the current block with
operations `new` and a terminator `term` and appends blocks `more` with labels made during the
run; for every block list in which `more` resolves, a state of the precondition gives a tail
`(new, term)` from which the model does not return. -/
def CTripleD (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (G : List MBlock → TailSet)
    (g : GenM Unit) (P : List MBlock → Nat → Regs → MemoryState → Prop) : Prop :=
  ∀ fs ms fs' ms', g ctx fs ms = .ok (((), fs'), ms') →
    fs.next ≤ fs'.next ∧ ∃ new term more,
      fs'.blocks = (fs.blocks.push (closeBlock fs new term)) ++ more.toArray ∧
      LabelsIn fs.next fs'.next more ∧
      ∀ bs, Resolves bs more → ∀ regs m, P bs fs.next regs m → DivTailG T call bs (G bs) new term regs m

theorem CTripleD.conseq {g : GenM Unit} {P P' : List MBlock → Nat → Regs → MemoryState → Prop}
    (h : CTripleD ctx T call G g P) (hP : ∀ bs n r m, P' bs n r m → P bs n r m) :
    CTripleD ctx T call G g P' := by
  intro fs ms fs' ms' hr
  obtain ⟨hn, new, term, more, hb, hl, hs⟩ := h fs ms fs' ms' hr
  exact ⟨hn, new, term, more, hb, hl, fun bs hres regs m hp => hs bs hres regs m (hP _ _ _ _ hp)⟩

/-- A precondition that never holds. -/
theorem CTripleD.falsePre {g : GenM Unit} {P : List MBlock → Nat → Regs → MemoryState → Prop}
    (hP : ∀ bs n r m, ¬ P bs n r m) (hg : ∀ fs ms fs' ms', g ctx fs ms = .ok (((), fs'), ms') →
      fs.next ≤ fs'.next ∧ ∃ new term more,
        fs'.blocks = (fs.blocks.push (closeBlock fs new term)) ++ more.toArray ∧
        LabelsIn fs.next fs'.next more) :
    CTripleD ctx T call G g P := by
  intro fs ms fs' ms' hr
  obtain ⟨hn, new, term, more, hb, hl⟩ := hg fs ms fs' ms' hr
  exact ⟨hn, new, term, more, hb, hl, fun bs _ regs m hp => (hP _ _ _ _ hp).elim⟩

/-- **A `TripleS` prefix**: operations in the current block that return or fail at a direct call,
before a generator whose blocks do not return. -/
theorem CTripleD.bind {α : Type} {g : GenM α} {k : α → GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q' : List MBlock → α → Nat → Regs → MemoryState → Prop}
    (hg : ∀ bs, TripleS ctx T call g (P bs) (Q' bs))
    (hk : ∀ a, CTripleD ctx T call G (k a) (fun bs => Q' bs a)) :
    CTripleD ctx T call G (g >>= k) P := by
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
      fun bs hres regs m hp => ?_⟩
    · rw [hb2, hb1]; simp only [closeBlock, hc1, ha1, ho1, Array.append_assoc]; simp
    · obtain ⟨-, -, -, -, new1', ho1', hs1⟩ := hg bs fs ms a fs' ms' hr
      have hnew : new1' = new1 := by
        rw [ho1] at ho1'
        have := congrArg Array.toList ho1'
        simp only [Array.toList_append, List.append_cancel_left_eq] at this
        simpa using this.symm
      subst hnew
      exact DivTailG.prefix ((hs1 regs m hp).mono fun s hq => hs2 bs hres s.1 s.2 hq)

theorem CTripleD.throw {α : Type} {e : CompileError} {f : α → GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop} :
    CTripleD ctx T call G (throw e >>= f) P := by
  intro fs ms fs' ms' h
  cases h

theorem CTripleD.bind_var {env : Compiler.Env} {x : FVarId} {f : String × RTy → GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop}
    (h : ∀ st, env.vars[x]? = some st → CTripleD ctx T call G (f st) P) :
    CTripleD ctx T call G (env.var x >>= f) P := by
  unfold Compiler.Env.var
  split
  · rename_i st hst
    rw [pure_bind]; exact h st hst
  · exact CTripleD.throw

end PureVeir.Proof
