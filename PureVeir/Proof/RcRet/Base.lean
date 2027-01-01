module

public import PureVeir.Proof.Mpn.Rules
public import PureVeir.Proof.RCCount
import all Veir.Interpreter.Memory

/-!
# Runs that return

The files of `RcRet` restate the specifications of the runtime and of the emitted code for runs that **return**: there is
no second alternative "or the run fails". In the namespace `RcRet`:

* `OkOrFail x Q` is `∃ a, x = .ok a ∧ Q a`. The name is that of the weak form, so that the restated proofs keep their text.
* `runFrom` and `runFuncCFG` do not depend on the fuel, which they take only to keep the old text: they are the result at
  any fuel that suffices (`runFrom_lim`, `runFuncCFG_lim`), and they satisfy the equation of one block (`runFrom_succ`).
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- **The run returns**, with the property `Q`. -/
def OkOrFail {α : Type} (x : Interp α) (Q : α → Prop) : Prop := ∃ a, x = .ok a ∧ Q a

theorem OkOrFail.ok {α : Type} {Q : α → Prop} {a : α} (h : Q a) : OkOrFail (.ok a) Q := ⟨a, rfl, h⟩

theorem OkOrFail.bind {γ δ : Type} {x : Interp γ} {f : γ → Interp δ} {Q : γ → Prop} {R : δ → Prop}
    (hx : OkOrFail x Q) (hf : ∀ a, Q a → OkOrFail (f a) R) : OkOrFail (x >>= f) R := by
  obtain ⟨a, rfl, ha⟩ := hx
  exact hf a ha

theorem OkOrFail.mono {α : Type} {x : Interp α} {Q Q' : α → Prop} (h : OkOrFail x Q)
    (hq : ∀ a, Q a → Q' a) : OkOrFail x Q' := by
  obtain ⟨a, h1, h2⟩ := h; exact ⟨a, h1, hq a h2⟩

theorem OkOrFail.and_ok {α : Type} {x : Interp α} {Q : α → Prop} (h : OkOrFail x Q) :
    OkOrFail x fun a => Q a ∧ x = .ok a := by
  obtain ⟨a, h1, h2⟩ := h; exact ⟨a, h1, h2, h1⟩

/-- A run that returns has the properties that the weak form gives. -/
theorem OkOrFail.weak {α : Type} {x : Interp α} {Q R : α → Prop} (h : OkOrFail x Q)
    (hw : PureVeir.Proof.OkOrFail x R) : OkOrFail x fun a => Q a ∧ R a := by
  obtain ⟨a, h1, h2⟩ := h
  rcases hw with ⟨op, h3⟩ | ⟨b, h3, h4⟩
  · rw [h1] at h3; cases h3
  · rw [h1] at h3; cases h3; exact ⟨a, h1, h2, h4⟩

theorem OkOrFail.toWeak {α : Type} {x : Interp α} {Q : α → Prop} (h : OkOrFail x Q) :
    PureVeir.Proof.OkOrFail x Q := .inr h

/-! ## Runs without fuel -/

variable {T : MTy → TypeAttr} {call : CallOracle}

open Classical in
/-- The run of blocks at a fuel that suffices; a failure if there is none. -/
noncomputable def runFrom (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock) (_ : Nat) (ops : List MOp)
    (term : MTerm) (regs : Regs) (m : MemoryState) : Interp (RuntimeValue × MemoryState) :=
  if h : ∃ F, PureVeir.Proof.runFrom T call bs F ops term regs m ≠ .fail none then
    PureVeir.Proof.runFrom T call bs (Classical.choose h) ops term regs m
  else .fail none

/-- Two fuels that suffice give the same run. -/
theorem runFrom_det {bs : List MBlock} {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState} {F G : Nat}
    (hF : PureVeir.Proof.runFrom T call bs F ops term regs m ≠ .fail none)
    (hG : PureVeir.Proof.runFrom T call bs G ops term regs m ≠ .fail none) :
    PureVeir.Proof.runFrom T call bs F ops term regs m = PureVeir.Proof.runFrom T call bs G ops term regs m := by
  have h1 := (runFrom_fuel T call bs F G ops term regs m).resolve_left hF
  have h2 := (runFrom_fuel T call bs G F ops term regs m).resolve_left hG
  rw [h1, h2, Nat.add_comm]

theorem runFrom_of {bs : List MBlock} {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState} {F : Nat}
    (f : Nat) (hF : PureVeir.Proof.runFrom T call bs F ops term regs m ≠ .fail none) :
    runFrom T call bs f ops term regs m = PureVeir.Proof.runFrom T call bs F ops term regs m := by
  unfold runFrom
  have h : ∃ F, PureVeir.Proof.runFrom T call bs F ops term regs m ≠ .fail none := ⟨F, hF⟩
  rw [dif_pos h]
  exact runFrom_det (Classical.choose_spec h) hF

theorem runFrom_none {bs : List MBlock} {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState} (f : Nat)
    (h : ∀ F, PureVeir.Proof.runFrom T call bs F ops term regs m = .fail none) :
    runFrom T call bs f ops term regs m = .fail none := by
  unfold runFrom
  rw [dif_neg fun ⟨F, hF⟩ => hF (h F)]

/-- The result of a run without fuel is the result at some fuel. -/
theorem runFrom_lim {bs : List MBlock} {f : Nat} {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState}
    {r : RuntimeValue × MemoryState} (h : runFrom T call bs f ops term regs m = .ok r) :
    ∃ F, PureVeir.Proof.runFrom T call bs F ops term regs m = .ok r := by
  by_cases he : ∃ F, PureVeir.Proof.runFrom T call bs F ops term regs m ≠ .fail none
  · obtain ⟨F, hF⟩ := he; exact ⟨F, by rw [← runFrom_of f hF]; exact h⟩
  · rw [runFrom_none f fun F => Classical.not_not.mp fun hF => he ⟨F, hF⟩] at h; cases h

/-- **The equation of one block.** -/
theorem runFrom_succ (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock) (f f' : Nat)
    (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState) :
    runFrom T call bs f' ops term regs m = (execOps T call ops (regs, m) >>= fun s =>
      termExit s.1 term >>= fun e => match e with
        | .inl rv => .ok (rv, s.2)
        | .inr (l, args) =>
          match blockOf bs l, args.mapM (fun a => s.1 a.1) with
          | some b, some vs =>
            match bindInto s.1 b.args vs with
            | some regs' => runFrom T call bs f b.ops.toList b.term regs' s.2
            | none => .fail none
          | _, _ => .fail none) := by
  -- a value `y` that the run has at every fuel `F + 1`
  have fix : ∀ y, (∀ F, PureVeir.Proof.runFrom T call bs (F + 1) ops term regs m = y) →
      runFrom T call bs f' ops term regs m = y := by
    intro y hy
    by_cases hn : y = .fail none
    · subst hn
      exact runFrom_none f' fun F => by cases F with
        | zero => simp [PureVeir.Proof.runFrom]
        | succ F => exact hy F
    · rw [runFrom_of f' (F := 1) (by rw [hy 0]; exact hn), hy 0]
  cases h1 : execOps T call ops (regs, m) with
  | fail op => exact fix _ fun F => by rw [PureVeir.Proof.runFrom_succ, h1]; rfl
  | ub op => exact fix _ fun F => by rw [PureVeir.Proof.runFrom_succ, h1]; rfl
  | ok s =>
    simp only [Interp.bind_ok]
    cases h2 : termExit s.1 term with
    | fail op => exact fix _ fun F => by rw [PureVeir.Proof.runFrom_succ, h1, Interp.bind_ok, h2]; rfl
    | ub op => exact fix _ fun F => by rw [PureVeir.Proof.runFrom_succ, h1, Interp.bind_ok, h2]; rfl
    | ok e =>
      simp only [Interp.bind_ok]
      cases e with
      | inl rv => exact fix _ fun F => by rw [PureVeir.Proof.runFrom_succ, h1, Interp.bind_ok, h2]; rfl
      | inr la =>
        obtain ⟨l, args⟩ := la
        cases h3 : blockOf bs l with
        | none =>
          exact fix _ fun F => by
            rw [PureVeir.Proof.runFrom_succ, h1, Interp.bind_ok, h2, Interp.bind_ok]; simp only [h3]
        | some b =>
          cases h4 : args.mapM (fun a => s.1 a.1) with
          | none =>
            exact fix _ fun F => by
              rw [PureVeir.Proof.runFrom_succ, h1, Interp.bind_ok, h2, Interp.bind_ok]; simp only [h3, h4]
          | some vs =>
            cases h5 : bindInto s.1 b.args vs with
            | none =>
              exact fix _ fun F => by
                rw [PureVeir.Proof.runFrom_succ, h1, Interp.bind_ok, h2, Interp.bind_ok]; simp only [h3, h4, h5]
            | some regs' =>
              have hs : ∀ F, PureVeir.Proof.runFrom T call bs (F + 1) ops term regs m =
                  PureVeir.Proof.runFrom T call bs F b.ops.toList b.term regs' s.2 := fun F => by
                rw [PureVeir.Proof.runFrom_succ, h1, Interp.bind_ok, h2, Interp.bind_ok]; simp only [h3, h4, h5]
              simp only [h3, h4, h5]
              by_cases he : ∃ F, PureVeir.Proof.runFrom T call bs F b.ops.toList b.term regs' s.2 ≠ .fail none
              · obtain ⟨F, hF⟩ := he
                rw [runFrom_of f hF, runFrom_of f' (F := F + 1) (by rw [hs]; exact hF), hs]
              · have hn : ∀ F, PureVeir.Proof.runFrom T call bs F b.ops.toList b.term regs' s.2 = .fail none :=
                  fun F => Classical.not_not.mp fun hF => he ⟨F, hF⟩
                rw [runFrom_none f hn]
                exact runFrom_none f' fun F => by cases F with
                  | zero => simp [PureVeir.Proof.runFrom]
                  | succ F => rw [hs]; exact hn F

/-- The fuel does not matter. -/
theorem runFrom_any (f f' : Nat) (bs : List MBlock) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState) :
    runFrom T call bs f ops term regs m = runFrom T call bs f' ops term regs m := rfl

/-- A function of several blocks, entered at its first block, without fuel. -/
noncomputable def runFuncCFG (T : MTy → TypeAttr) (call : CallOracle) (fuel : Nat) (fn : MFunc)
    (args : Array RuntimeValue) (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match fn.blocks with
  | b :: _ =>
    match bindArgs b.args args.toList with
    | some regs => do
      let (rv, m') ← runFrom T call fn.blocks fuel b.ops.toList b.term regs
        { m with depth := m.depth + 1 }
      return (m'.popFrame m.depth, #[rv])
    | none => .fail none
  | [] => .fail none

/-- **The result of a call without fuel is the result at some fuel.** -/
theorem runFuncCFG_lim {f : Nat} {fn : MFunc} {args : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : runFuncCFG T call f fn args m = .ok r) :
    ∃ F, PureVeir.Proof.runFuncCFG T call F fn args m = .ok r := by
  unfold runFuncCFG at h
  unfold PureVeir.Proof.runFuncCFG
  cases hb : fn.blocks with
  | nil => rw [hb] at h; cases h
  | cons b bs =>
    rw [hb] at h
    cases hr : bindArgs b.args args.toList with
    | none => simp only [hr] at h; cases h
    | some regs =>
      simp only [hr] at h ⊢
      obtain ⟨⟨rv, m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
      obtain ⟨F, hF⟩ := runFrom_lim h1
      exact ⟨F, by rw [hF]; exact h2⟩

/-- The run at a fuel that returns is the run without fuel. -/
theorem runFuncCFG_of {F : Nat} (f : Nat) {fn : MFunc} {args : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : PureVeir.Proof.runFuncCFG T call F fn args m = .ok r) :
    runFuncCFG T call f fn args m = .ok r := by
  unfold PureVeir.Proof.runFuncCFG at h
  unfold runFuncCFG
  cases hb : fn.blocks with
  | nil => rw [hb] at h; cases h
  | cons b bs =>
    rw [hb] at h
    cases hr : bindArgs b.args args.toList with
    | none => simp only [hr] at h; cases h
    | some regs =>
      simp only [hr] at h ⊢
      obtain ⟨⟨rv, m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
      rw [runFrom_of f (F := F) (by rw [h1]; intro h; cases h), h1]; exact h2

end PureVeir.Proof.RcRet
