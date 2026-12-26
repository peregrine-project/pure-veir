module

public import PureVeir.Proof.GenOps

/-!
# Triples whose failures are failures of the oracle at a direct call

pure-veir's per-operation triples (`Triple`, `Gen.lean`) conclude `OkOrFail` on the model's run
of the emitted operations: the operations return with the postcondition, or the run fails, at any
operation. The divergence counterpart of the code-level simulation (lean-to-lambdabox
`Middle/Div/`, the dual of `CTriple`) runs a block of the emitted code up to a call whose λpure
counterpart diverges; the prefix before that call must return or fail at a direct call, where
VeIR fails too (through the same oracle). A failure of the model at another operation (a missing
register, a load out of bounds) says nothing of VeIR's run.

This file states the strengthening:

* `CallFails call o s`: `o` is a direct call whose operands are defined in `s` and whose oracle
  diverges (`ub none`, VeIR's least element, which a Kleene iterate of VeIR's knot returns on a
  call it has not unfolded) or fails (`DivOrFailI`), or an `addressof` of a symbol without a
  global (`addressof`);
* `RunsC T call ops s Q`: the operations `ops` from `s` return in a state with `Q`, or run (each
  operation returning) until a direct call whose oracle diverges or fails;
* `TripleS`: `Triple` with `RunsC` in place of `OkOrFail (execOps …)`, and the same rules
  (`pure`, `bind`, `conseq`, `of_run_eq`, `counter`, `throw`, `read`, `modifyMod`, `fresh`,
  `emit`).

`TripleS.toTriple` (from `RunsC.okOrFail`) is the weakening to pure-veir's `Triple` against an
oracle that does not return `ub none` (`NoDivOracle`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Compiler.LCNF

/-! ## Runs that fail only at a direct call -/

/-- **A result that diverges or fails**: VeIR's least element `ub none` (the value of a
`partial_fixpoint` on a run that does not end, and of a Kleene iterate below the run) or a
failure. -/
def DivOrFailI {α : Type} (x : Interp α) : Prop := x = .ub none ∨ ∃ o, x = .fail o

/-- A result that diverges or fails, or returns with `Q`. -/
def OkOrDivFail {α : Type} (x : Interp α) (Q : α → Prop) : Prop :=
  DivOrFailI x ∨ ∃ a, x = .ok a ∧ Q a

theorem OkOrFail.okOrDivFail {α : Type} {x : Interp α} {Q : α → Prop} (h : OkOrFail x Q) :
    OkOrDivFail x Q := by
  rcases h with ⟨o, h⟩ | h
  · exact .inl (.inr ⟨o, h⟩)
  · exact .inr h

theorem DivOrFailI.bind {α β : Type} {x : Interp α} (h : DivOrFailI x) (f : α → Interp β) :
    DivOrFailI (x >>= f) := by
  rcases h with rfl | ⟨o, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨o, rfl⟩

/-- **A direct call whose oracle diverges or fails**: the operands are defined and the oracle's
result on them diverges or fails; or an `addressof` of a symbol without a global,
which fails in the model and in VeIR. -/
def CallFails (call : CallOracle) : MOp → Regs × MemoryState → Prop
  | .call _ _ f args, (regs, m) => ∃ vs, args.mapM (fun a => regs a.1) = some vs ∧
      DivOrFailI (call (sym f) vs.toArray m)
  | .addressof _ sy, (_, m) => m.pointerToGlobal (sym sy) = none
  | _, _ => False

theorem CallFails.execOp {T : MTy → TypeAttr} {call : CallOracle} :
    ∀ {o : MOp} {s : Regs × MemoryState}, CallFails call o s → DivOrFailI (execOp T call o s)
  | .call r rty f args, (regs, m), ⟨vs, hvs, hd⟩ => by
    simp only [PureVeir.Proof.execOp, hvs]
    exact hd.bind _
  | .addressof r sy, (regs, m), hg => by
    simp only [PureVeir.Proof.execOp]
    rw [hg]
    exact .inr ⟨none, rfl⟩

/-- **The operations return with `Q`, or run until a direct call whose oracle fails.** -/
def RunsC (T : MTy → TypeAttr) (call : CallOracle) :
    List MOp → Regs × MemoryState → (Regs × MemoryState → Prop) → Prop
  | [], s, Q => Q s
  | o :: os, s, Q => CallFails call o s ∨ ∃ s', execOp T call o s = .ok s' ∧ RunsC T call os s' Q

variable {T : MTy → TypeAttr} {call : CallOracle}

theorem RunsC.nil {s : Regs × MemoryState} {Q : Regs × MemoryState → Prop} (h : Q s) :
    RunsC T call [] s Q := h

/-- `RunsC` is `OkOrDivFail` with the divergences and failures at direct calls. -/
theorem RunsC.okOrDivFail :
    ∀ {ops : List MOp} {s : Regs × MemoryState} {Q : Regs × MemoryState → Prop},
      RunsC T call ops s Q → OkOrDivFail (execOps T call ops s) Q
  | [], s, Q, h => by rw [execOps_nil]; exact .inr ⟨s, rfl, h⟩
  | o :: os, s, Q, h => by
    rw [execOps_cons]
    rcases h with h | ⟨s', he, h⟩
    · exact .inl ((h.execOp (T := T)).bind _)
    · rw [he]; exact RunsC.okOrDivFail h

/-- An oracle that does not return `ub none`. -/
def NoDivOracle (call : CallOracle) : Prop := ∀ f vs m, call f vs m ≠ .ub none

/-- Against an oracle that does not return `ub none`, `RunsC` is `OkOrFail` with the failures at
direct calls. -/
theorem RunsC.okOrFail (hc : NoDivOracle call) :
    ∀ {ops : List MOp} {s : Regs × MemoryState} {Q : Regs × MemoryState → Prop},
      RunsC T call ops s Q → OkOrFail (execOps T call ops s) Q
  | [], s, Q, h => by rw [execOps_nil]; exact OkOrFail.ok h
  | o :: os, s, Q, h => by
    rw [execOps_cons]
    rcases h with h | ⟨s', he, h⟩
    · match o, s, h with
      | .call r rty f args, (regs, m), ⟨vs, hvs, hd⟩ =>
        rcases hd with hd | ⟨e, he⟩
        · exact absurd hd (hc _ _ _)
        · simp only [PureVeir.Proof.execOp, hvs, Interp.bind_def, he]
          exact .inl ⟨e, rfl⟩
      | .addressof r sy, (regs, m), hg =>
        simp only [PureVeir.Proof.execOp]
        rw [hg]
        exact .inl ⟨none, rfl⟩
    · rw [he]; exact RunsC.okOrFail hc h

theorem RunsC.mono :
    ∀ {ops : List MOp} {s : Regs × MemoryState} {Q R : Regs × MemoryState → Prop},
      RunsC T call ops s Q → (∀ s', Q s' → R s') → RunsC T call ops s R
  | [], _, _, _, h, hQR => hQR _ h
  | _ :: _, _, _, _, h, hQR => by
    rcases h with h | ⟨s', he, h⟩
    · exact .inl h
    · exact .inr ⟨s', he, RunsC.mono h hQR⟩

/-- Sequencing: a run of `ops₁` to states from which `ops₂` runs. -/
theorem RunsC.append :
    ∀ {ops₁ ops₂ : List MOp} {s : Regs × MemoryState} {Q : Regs × MemoryState → Prop},
      RunsC T call ops₁ s (fun s' => RunsC T call ops₂ s' Q) → RunsC T call (ops₁ ++ ops₂) s Q
  | [], _, _, _, h => h
  | _ :: _, _, _, _, h => by
    rcases h with h | ⟨s', he, h⟩
    · exact .inl h
    · exact .inr ⟨s', he, RunsC.append h⟩

/-- A run that returns. -/
theorem RunsC.of_ok :
    ∀ {ops : List MOp} {s s' : Regs × MemoryState} {Q : Regs × MemoryState → Prop},
      execOps T call ops s = .ok s' → Q s' → RunsC T call ops s Q
  | [], s, s', Q, he, hq => by rw [execOps_nil] at he; cases he; exact hq
  | _ :: _, s, s', Q, he, hq => by
    rw [execOps_cons] at he
    obtain ⟨s₁, h1, h2⟩ := Interp.bind_eq_ok he
    exact .inr ⟨s₁, h1, RunsC.of_ok h2 hq⟩

/-- One operation: it returns with `Q`, or it is a direct call whose oracle fails. -/
theorem RunsC.single {o : MOp} {s : Regs × MemoryState} {Q : Regs × MemoryState → Prop}
    (h : CallFails call o s ∨ ∃ s', execOp T call o s = .ok s' ∧ Q s') : RunsC T call [o] s Q := by
  rcases h with h | ⟨s', he, hq⟩
  · exact .inl h
  · exact .inr ⟨s', he, hq⟩

/-- A run of `ops` that diverges or fails reaches a direct call whose oracle diverges or
fails. -/
theorem RunsC.callFails_of_divOrFail :
    ∀ {ops : List MOp} {s : Regs × MemoryState} {Q : Regs × MemoryState → Prop},
      RunsC T call ops s Q → DivOrFailI (execOps T call ops s) →
        ∃ pre o post s', ops = pre ++ o :: post ∧ execOps T call pre s = .ok s' ∧
          CallFails call o s'
  | [], s, Q, _, he => by rw [execOps_nil] at he; rcases he with he | ⟨_, he⟩ <;> cases he
  | o :: os, s, Q, h, he => by
    rcases h with h | ⟨s', hs', h⟩
    · exact ⟨[], o, os, s, rfl, rfl, h⟩
    · rw [execOps_cons, hs'] at he
      obtain ⟨pre, o', post, s'', hops, hpre, hc⟩ := RunsC.callFails_of_divOrFail h he
      refine ⟨o :: pre, o', post, s'', by rw [hops]; rfl, ?_, hc⟩
      rw [execOps_cons, hs']; exact hpre

/-! ## Triples -/

variable {α β : Type}

/-- **`Triple` with failures at direct calls only**: the emitted operations, run from a state of
the precondition, return in a state of the postcondition or run until a direct call whose oracle
fails (`RunsC`). -/
def TripleS (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (g : GenM α)
    (P : Nat → Regs → MemoryState → Prop) (Q : α → Nat → Regs → MemoryState → Prop) : Prop :=
  ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') →
    fs'.blocks = fs.blocks ∧ fs'.cur = fs.cur ∧ fs'.curArgs = fs.curArgs ∧ fs.next ≤ fs'.next ∧
    ∃ new : List MOp, fs'.ops = fs.ops ++ new.toArray ∧
      ∀ regs m, P fs.next regs m → RunsC T call new (regs, m) fun s => Q a fs'.next s.1 s.2

variable {ctx : FnCtx}

/-- **The strengthening**: against an oracle that does not return `ub none` (as pure-veir's
oracles, whose clauses `CallSpec`, `AllocSpecN` … are `OkOrFail`), a `TripleS` is a `Triple`. -/
theorem TripleS.toTriple (hc : NoDivOracle call) {g : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} (h : TripleS ctx T call g P Q) :
    Triple ctx T call g P Q := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, h6⟩ := h fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun regs m hp => (h6 regs m hp).okOrFail hc⟩

theorem TripleS.pure (a : α) (Q : α → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (Pure.pure a : GenM α) (Q a) Q := by
  intro fs ms a' fs' ms' h
  change Except.ok ((a, fs), ms) = _ at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, [], by simp, fun regs m hp => hp⟩

theorem TripleS.bind {g : GenM α} {f : α → GenM β} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} {R : β → Nat → Regs → MemoryState → Prop}
    (hg : TripleS ctx T call g P Q) (hf : ∀ a, TripleS ctx T call (f a) (Q a) R) :
    TripleS ctx T call (g >>= f) P R := by
  intro fs ms b fs'' ms'' h
  change (do let ((a, fs'), ms') ← g ctx fs ms; f a ctx fs' ms') = _ at h
  cases hr : g ctx fs ms with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨⟨a, fs'⟩, ms'⟩ := r
    rw [hr] at h
    change f a ctx fs' ms' = _ at h
    obtain ⟨hb1, hc1, ha1, hn1, new1, ho1, hs1⟩ := hg fs ms a fs' ms' hr
    obtain ⟨hb2, hc2, ha2, hn2, new2, ho2, hs2⟩ := hf a fs' ms' b fs'' ms'' h
    refine ⟨hb2.trans hb1, hc2.trans hc1, ha2.trans ha1, Nat.le_trans hn1 hn2, new1 ++ new2,
      by rw [ho2, ho1]; simp, fun regs m hp => ?_⟩
    exact RunsC.append ((hs1 regs m hp).mono fun s hs => hs2 s.1 s.2 hs)

theorem TripleS.conseq {g : GenM α} {P P' : Nat → Regs → MemoryState → Prop}
    {Q Q' : α → Nat → Regs → MemoryState → Prop} (h : TripleS ctx T call g P Q)
    (hP : ∀ n r m, P' n r m → P n r m) (hQ : ∀ a n r m, Q a n r m → Q' a n r m) :
    TripleS ctx T call g P' Q' := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, h6⟩ := h fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun regs m hp =>
    (h6 regs m (hP _ _ _ hp)).mono fun s hs => hQ _ _ _ _ hs⟩

/-- The shape of the operations of `g`, from any strong triple of `g`: a strong triple whose
precondition never holds. -/
theorem TripleS.false_of {α : Type} {g : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} (h : TripleS ctx T call g P Q)
    (Q' : α → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call g (fun _ _ _ => False) Q' := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, -⟩ := h fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun _ _ hp => hp.elim⟩

/-- **A proposition of the precondition may be assumed**, given a strong triple
of `g` for the shape of its operations. -/
theorem TripleS.assume {α : Type} {g : GenM α} {P P' : Nat → Regs → MemoryState → Prop}
    {Q Q' : α → Nat → Regs → MemoryState → Prop} (φ : Prop)
    (h : φ → TripleS ctx T call g P Q) (h0 : TripleS ctx T call g P' Q') :
    TripleS ctx T call g (fun n r m => P n r m ∧ φ) Q := by
  by_cases hφ : φ
  · exact TripleS.conseq (h hφ) (fun _ _ _ hp => hp.1) (fun _ _ _ _ h => h)
  · exact TripleS.conseq (h0.false_of Q) (fun _ _ _ hp => hφ hp.2) (fun _ _ _ _ h => h)

theorem TripleS.of_run_eq {g g' : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} (he : g ctx = g' ctx)
    (h : TripleS ctx T call g' P Q) : TripleS ctx T call g P Q := by
  unfold TripleS; rw [he]; exact h

theorem TripleS.counter {g : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop}
    (h : ∀ n₀, TripleS ctx T call g (fun n r m => n = n₀ ∧ P n r m)
      (fun a n r m => n₀ ≤ n ∧ Q a n r m)) :
    TripleS ctx T call g P Q := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, h6⟩ := h fs.next fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun regs m hp =>
    (h6 regs m ⟨rfl, hp⟩).mono fun s hs => hs.2⟩

theorem TripleS.throw {e : CompileError} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} :
    TripleS ctx T call (throw e : GenM α) P Q := by
  intro fs ms a fs' ms' h
  cases h

theorem TripleS.read (Q : FnCtx → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (MonadReader.read : GenM FnCtx) (Q ctx) Q := by
  intro fs ms a fs' ms' h
  change Except.ok ((ctx, fs), ms) = _ at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, [], by simp, fun regs m hp => hp⟩

theorem TripleS.modifyMod (f : ModState → ModState) (Q : Unit → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (modifyThe ModState f : GenM Unit) (Q ()) Q := by
  intro fs ms a fs' ms' h
  change Except.ok (((), fs), f ms) = _ at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, [], by simp, fun regs m hp => hp⟩

theorem TripleS.fresh {p : String} (Q : String → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (PureVeir.Compiler.fresh p)
      (fun n r m => Q (p ++ toString n) (n + 1) r m) Q := by
  intro fs ms a fs' ms' h
  change Except.ok ((p ++ toString fs.next, { fs with next := fs.next + 1 }), ms) = _ at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_succ _, [], by simp, fun regs m hp => hp⟩

/-- One operation: it returns in a state of the postcondition, or it is a direct call whose oracle
fails. -/
theorem TripleS.emit (o : MOp) (Q : Unit → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (PureVeir.Compiler.emit o)
      (fun n r m => CallFails call o (r, m) ∨
        ∃ s', execOp T call o (r, m) = .ok s' ∧ Q () n s'.1 s'.2) Q := by
  intro fs ms a fs' ms' h
  change Except.ok (((), { fs with ops := fs.ops.push o }), ms) = _ at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, [o], by simp, fun regs m hp => RunsC.single hp⟩

/-- One operation that returns. -/
theorem TripleS.emit_ok (o : MOp) (Q : Unit → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (PureVeir.Compiler.emit o)
      (fun n r m => ∃ s', execOp T call o (r, m) = .ok s' ∧ Q () n s'.1 s'.2) Q :=
  TripleS.conseq (TripleS.emit o Q) (fun _ _ _ h => .inr h) (fun _ _ _ _ h => h)

/-- A direct call: the oracle diverges or fails, or it returns one value and the postcondition
holds of the registers with the result set. -/
theorem TripleS.emit_call {r : String} {rty : MTy} {f : String} {args : List MArg}
    (Q : Unit → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (PureVeir.Compiler.emit (.call r rty f args))
      (fun n regs m => ∃ vs, args.mapM (fun a => regs a.1) = some vs ∧
        OkOrDivFail (call (sym f) vs.toArray m) fun res =>
          ∃ rv, res.2 = #[rv] ∧ Q () n (regs.set r rv) res.1) Q := by
  refine TripleS.conseq (TripleS.emit _ Q) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨vs, hvs, h⟩
  rcases h with hd | ⟨⟨m', rs⟩, he, rv, hrs, hq⟩
  · exact .inl ⟨vs, hvs, hd⟩
  · refine .inr ⟨(regs.set r rv, m'), ?_, hq⟩
    simp only at hrs
    subst hrs
    simp only [PureVeir.Proof.execOp, hvs, Interp.bind_def, he]
    rfl

end PureVeir.Proof
