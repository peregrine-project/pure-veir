module

public import PureVeir.Proof.MSem
public import Lean.Expr
import all Lean.Expr

/-!
# Specifications of the emitter's generators

The emitter is a monadic program (`GenM`: a reader of `FnCtx`, a state `FnState` with the name
counter and the operations of the current block, a state `ModState`, errors). `Triple ctx T call g
P Q` says: every successful run of `g` with context `ctx` leaves the blocks and the current block
header alone, increases the counter, and appends operations `new` to the current block; from
registers and memory satisfying `P` (at the counter before the run), `execOps` of `new` fails or
ends in registers and memory satisfying `Q` (with the result and the counter after the run). The
rules are those of a Hoare logic for a state monad (`Triple.bind`, `Triple.pure`, ...), the
primitive generators `fresh` and `emit`, and the loops of the emitter (`Triple.forList`).

Names: `fresh p` returns `p ++ toString n` for the counter `n`; for prefixes without digits,
two such names with different counters differ (`fresh_ne`). `OldName n s`: `s` was made by
`fresh` before the counter reached `n`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## `FVarId` has a lawful `BEq` -/

theorem fvarId_eq_of_beq {a b : FVarId} (h : (a == b) = true) : a = b := by
  cases a with | mk a => cases b with | mk b =>
  have h' : (a == b) = true := h
  rw [eq_of_beq h']

instance : LawfulBEq FVarId where
  eq_of_beq := fvarId_eq_of_beq
  rfl := by intro a; cases a with | mk a => exact (beq_self_eq_true a : (a == a) = true)

/-! ## Names -/

def DigitFree (p : String) : Prop := ∀ c ∈ p.toList, c.isDigit = false

/-- `s` is a name that `fresh` made at a counter below `n`. -/
def OldName (n : Nat) (s : String) : Prop := ∃ p k, DigitFree p ∧ k < n ∧ s = p ++ toString k

theorem dropWhile_nondigit_append {l d : List Char} (hl : ∀ c ∈ l, c.isDigit = false)
    (hd : ∃ c t, d = c :: t ∧ c.isDigit = true) :
    (l ++ d).dropWhile (fun c => !c.isDigit) = d := by
  induction l with
  | nil =>
    obtain ⟨c, t, rfl, hc⟩ := hd
    simp [hc]
  | cons a l ih =>
    have ha := hl a (by simp)
    rw [List.cons_append, List.dropWhile_cons]
    simp only [ha, Bool.not_false, ↓reduceIte]
    exact ih fun c hc => hl c (by simp [hc])

theorem toDigits_head (k : Nat) : ∃ c t, Nat.toDigits 10 k = c :: t ∧ c.isDigit = true := by
  cases h : Nat.toDigits 10 k with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons c t =>
    exact ⟨c, t, rfl, Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) (by rw [h]; simp)⟩

theorem toList_name (p : String) (k : Nat) :
    (p ++ toString k).toList = p.toList ++ Nat.toDigits 10 k := by
  rw [String.toList_append, Nat.toString_eq_repr, Nat.toList_repr]

theorem fresh_ne {p q : String} {k j : Nat} (hp : DigitFree p) (hq : DigitFree q)
    (h : p ++ toString k = q ++ toString j) : k = j := by
  have h1 := congrArg (fun s : String => s.toList.dropWhile (fun c => !c.isDigit)) h
  simp only [toList_name] at h1
  rw [dropWhile_nondigit_append hp (toDigits_head k),
    dropWhile_nondigit_append hq (toDigits_head j)] at h1
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h1
  simpa using this

theorem OldName.mono {n n' : Nat} {s : String} (h : OldName n s) (hn : n ≤ n') : OldName n' s := by
  obtain ⟨p, k, hp, hk, rfl⟩ := h; exact ⟨p, k, hp, by omega, rfl⟩

theorem OldName.ne {n : Nat} {s q : String} {j : Nat} (h : OldName n s) (hq : DigitFree q)
    (hj : n ≤ j) : s ≠ q ++ toString j := by
  obtain ⟨p, k, hp, hk, rfl⟩ := h
  intro he; have := fresh_ne hp hq he; omega

theorem oldName_new {q : String} {n : Nat} (hq : DigitFree q) : OldName (n + 1) (q ++ toString n) :=
  ⟨q, n, hq, by omega, rfl⟩

/-- Registers agree on the names made before `n`. -/
def AgreeBelow (n : Nat) (r r' : Regs) : Prop := ∀ s, OldName n s → r' s = r s

theorem AgreeBelow.refl (n : Nat) (r : Regs) : AgreeBelow n r r := fun _ _ => rfl

theorem AgreeBelow.trans {n : Nat} {r₁ r₂ r₃ : Regs} (h₁ : AgreeBelow n r₁ r₂)
    (h₂ : AgreeBelow n r₂ r₃) : AgreeBelow n r₁ r₃ := fun s hs => (h₂ s hs).trans (h₁ s hs)

theorem AgreeBelow.mono {n n' : Nat} {r r' : Regs} (h : AgreeBelow n' r r') (hn : n ≤ n') :
    AgreeBelow n r r' := fun s hs => h s (hs.mono hn)

theorem AgreeBelow.set {n j : Nat} {r : Regs} {q : String} (hq : DigitFree q) (hj : n ≤ j)
    (v : RuntimeValue) : AgreeBelow n r (r.set (q ++ toString j) v) :=
  fun s hs => Regs.set_other r v (hs.ne hq hj)

/-! ## Triples -/

variable {α β : Type}

/-- See the module doc. -/
def Triple (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (g : GenM α)
    (P : Nat → Regs → MemoryState → Prop) (Q : α → Nat → Regs → MemoryState → Prop) : Prop :=
  ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') →
    fs'.blocks = fs.blocks ∧ fs'.cur = fs.cur ∧ fs'.curArgs = fs.curArgs ∧ fs.next ≤ fs'.next ∧
    ∃ new : List MOp, fs'.ops = fs.ops ++ new.toArray ∧
      ∀ regs m, P fs.next regs m →
        OkOrFail (execOps T call new (regs, m)) fun s => Q a fs'.next s.1 s.2

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

theorem OkOrFail.bind {γ δ : Type} {x : Interp γ} {f : γ → Interp δ} {Q : γ → Prop}
    {R : δ → Prop} (hx : OkOrFail x Q) (hf : ∀ a, Q a → OkOrFail (f a) R) :
    OkOrFail (x >>= f) R := by
  rcases hx with ⟨op, rfl⟩ | ⟨a, rfl, ha⟩
  · exact .inl ⟨op, rfl⟩
  · exact hf a ha

theorem OkOrFail.ok {γ : Type} {a : γ} {Q : γ → Prop} (h : Q a) : OkOrFail (.ok a) Q :=
  .inr ⟨a, rfl, h⟩

theorem OkOrFail.mono {γ : Type} {x : Interp γ} {Q R : γ → Prop} (h : OkOrFail x Q)
    (hQR : ∀ a, Q a → R a) : OkOrFail x R := by
  rcases h with h | ⟨a, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨a, h1, hQR a h2⟩

theorem Triple.pure (a : α) (Q : α → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (Pure.pure a : GenM α) (Q a) Q := by
  intro fs ms a' fs' ms' h
  change Except.ok ((a, fs), ms) = _ at h
  cases h
  refine ⟨rfl, rfl, rfl, Nat.le_refl _, [], by simp, fun regs m hp => ?_⟩
  exact OkOrFail.ok hp

theorem Triple.bind {g : GenM α} {f : α → GenM β} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} {R : β → Nat → Regs → MemoryState → Prop}
    (hg : Triple ctx T call g P Q) (hf : ∀ a, Triple ctx T call (f a) (Q a) R) :
    Triple ctx T call (g >>= f) P R := by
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
    rw [execOps_append]
    exact (hs1 regs m hp).bind fun s hs => hs2 s.1 s.2 hs

theorem Triple.conseq {g : GenM α} {P P' : Nat → Regs → MemoryState → Prop}
    {Q Q' : α → Nat → Regs → MemoryState → Prop} (h : Triple ctx T call g P Q)
    (hP : ∀ n r m, P' n r m → P n r m) (hQ : ∀ a n r m, Q a n r m → Q' a n r m) :
    Triple ctx T call g P' Q' := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, h6⟩ := h fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun regs m hp =>
    (h6 regs m (hP _ _ _ hp)).mono fun s hs => hQ _ _ _ _ hs⟩

/-- A premise `φ` of a triple as a part of the precondition: `h0`, any triple of the
    same generator, gives the shape of the generated operations when `φ` fails. -/
theorem Triple.of_pre {φ : Prop} {g : GenM α} {P P₀ : Nat → Regs → MemoryState → Prop}
    {Q Q₀ : α → Nat → Regs → MemoryState → Prop} (h : φ → Triple ctx T call g P Q)
    (h0 : Triple ctx T call g P₀ Q₀) : Triple ctx T call g (fun n r m => P n r m ∧ φ) Q := by
  by_cases hφ : φ
  · exact (h hφ).conseq (fun _ _ _ h => h.1) (fun _ _ _ _ h => h)
  · intro fs ms a fs' ms' hr
    obtain ⟨h1, h2, h3, h4, new, h5, -⟩ := h0 fs ms a fs' ms' hr
    exact ⟨h1, h2, h3, h4, new, h5, fun _ _ hp => absurd hp.2 hφ⟩

/-- Two generators that agree on the context have the same triples. -/
theorem Triple.of_run_eq {g g' : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} (he : g ctx = g' ctx)
    (h : Triple ctx T call g' P Q) : Triple ctx T call g P Q := by
  unfold Triple; rw [he]; exact h

/-- A precondition that holds at every counter can be strengthened by the counter's lower
    bound: the run starts at some counter `n` and ends at `n' ≥ n`. -/
theorem Triple.counter {g : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop}
    (h : ∀ n₀, Triple ctx T call g (fun n r m => n = n₀ ∧ P n r m)
      (fun a n r m => n₀ ≤ n ∧ Q a n r m)) :
    Triple ctx T call g P Q := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, h6⟩ := h fs.next fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun regs m hp =>
    (h6 regs m ⟨rfl, hp⟩).mono fun s hs => hs.2⟩

theorem Triple.throw {e : CompileError} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} :
    Triple ctx T call (throw e : GenM α) P Q := by
  intro fs ms a fs' ms' h
  cases h

theorem Triple.read (Q : FnCtx → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (MonadReader.read : GenM FnCtx) (Q ctx) Q := by
  intro fs ms a fs' ms' h
  change Except.ok ((ctx, fs), ms) = _ at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, [], by simp, fun regs m hp => OkOrFail.ok hp⟩

theorem Triple.modifyMod (f : ModState → ModState) (Q : Unit → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (modifyThe ModState f : GenM Unit) (Q ()) Q := by
  intro fs ms a fs' ms' h
  change Except.ok (((), fs), f ms) = _ at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, [], by simp, fun regs m hp => OkOrFail.ok hp⟩

theorem Triple.fresh {p : String} (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (PureVeir.Compiler.fresh p)
      (fun n r m => Q (p ++ toString n) (n + 1) r m) Q := by
  intro fs ms a fs' ms' h
  change Except.ok ((p ++ toString fs.next, { fs with next := fs.next + 1 }), ms) = _ at h
  cases h
  refine ⟨rfl, rfl, rfl, Nat.le_succ _, [], by simp, fun regs m hp => OkOrFail.ok ?_⟩
  exact hp

theorem Triple.emit (o : MOp) (Q : Unit → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (PureVeir.Compiler.emit o)
      (fun n r m => OkOrFail (execOp T call o (r, m)) fun s => Q () n s.1 s.2) Q := by
  intro fs ms a fs' ms' h
  change Except.ok (((), { fs with ops := fs.ops.push o }), ms) = _ at h
  cases h
  refine ⟨rfl, rfl, rfl, Nat.le_refl _, [o], by simp, fun regs m hp => ?_⟩
  rw [execOps_cons]
  exact hp.bind fun s hs => by rw [execOps_nil]; exact OkOrFail.ok hs

end PureVeir.Proof
