module

public import PureVeir.Proof.RCCall
import all Veir.Interpreter.Memory

/-!
# An oracle for the RC runtime functions exists

The counted-heap theorems take an oracle `call` with
`call (sym "pg_dec") = runFuncCFG T call (fi + 6) decFnLit` (the same oracle runs the literal and
answers its recursive calls), and likewise for `pg_inc`, `pg_free`, `pg_alloc`. Here: such an
oracle exists. Results are ordered with `fail none` below everything (`FLe`); the interpreter is
monotone in the oracle and asks it finitely many questions, so the iterates of the functional that
answers the four symbols, from the oracle that fails everywhere, have a limit, and the limit is a
fixed point (`rcOracle_exists`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler

/-- `x` is below `y`: `x` is `fail none` or `x` is `y`. -/
def FLe {α : Type} (x y : Interp α) : Prop := x = .fail none ∨ x = y

/-- The oracle `c₁` is below `c₂` pointwise. -/
def OFLe (c₁ c₂ : CallOracle) : Prop := ∀ s a m, FLe (c₁ s a m) (c₂ s a m)

theorem FLe.bind {α β : Type} {x y : Interp α} {f g : α → Interp β} (h : FLe x y)
    (hf : ∀ a, FLe (f a) (g a)) : FLe (x >>= f) (y >>= g) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · cases x with
    | ok a => exact hf a
    | ub op => exact .inr rfl
    | fail op => exact .inr rfl

theorem FLe.trans {α : Type} {x y z : Interp α} (h₁ : FLe x y) (h₂ : FLe y z) : FLe x z := by
  rcases h₁ with h | rfl
  · exact .inl h
  · exact h₂

variable {T : MTy → TypeAttr}

theorem execOp_fle {c₁ c₂ : CallOracle} (h : OFLe c₁ c₂) (o : MOp) (s : Regs × MemoryState) :
    FLe (execOp T c₁ o s) (execOp T c₂ o s) := by
  obtain ⟨regs, m⟩ := s
  cases o with
  | call x t f args =>
    simp only [execOp]
    split
    · exact FLe.bind (h _ _ _) fun _ => .inr rfl
    · exact .inr rfl
  | callInd x t fp args =>
    simp only [execOp]
    split
    · split
      · exact FLe.bind (h _ _ _) fun _ => .inr rfl
      · exact .inr rfl
    all_goals exact .inr rfl
  | const _ ty _ => cases ty <;> exact .inr rfl
  | binop _ _ ty _ _ => cases ty <;> exact .inr rfl
  | icmp _ _ ty _ _ => cases ty <;> exact .inr rfl
  | _ => exact .inr rfl

theorem execOps_fle {c₁ c₂ : CallOracle} (h : OFLe c₁ c₂) :
    ∀ (os : List MOp) (s : Regs × MemoryState), FLe (execOps T c₁ os s) (execOps T c₂ os s)
  | [], s => .inr rfl
  | o :: os, s => by
    rw [execOps_cons, execOps_cons]
    exact FLe.bind (execOp_fle h o s) fun s' => execOps_fle h os s'

theorem runFrom_fle {c₁ c₂ : CallOracle} (h : OFLe c₁ c₂) (bs : List MBlock) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState),
      FLe (runFrom T c₁ bs fuel ops term regs m) (runFrom T c₂ bs fuel ops term regs m)
  | 0, _, _, _, _ => .inr rfl
  | fuel + 1, ops, term, regs, m => by
    simp only [runFrom]
    refine FLe.bind (execOps_fle h ops (regs, m)) fun ⟨regs', m'⟩ => ?_
    have hj : ∀ (l : String) (args : List MArg),
        FLe (match blockOf bs l, args.mapM (fun a => regs' a.1) with
          | some b, some vs =>
            match bindInto regs' b.args vs with
            | some regs'' => runFrom T c₁ bs fuel b.ops.toList b.term regs'' m'
            | none => .fail none
          | _, _ => .fail none)
        (match blockOf bs l, args.mapM (fun a => regs' a.1) with
          | some b, some vs =>
            match bindInto regs' b.args vs with
            | some regs'' => runFrom T c₂ bs fuel b.ops.toList b.term regs'' m'
            | none => .fail none
          | _, _ => .fail none) := by
      intro l args
      split
      · split
        · exact runFrom_fle h bs fuel _ _ _ _
        · exact .inr rfl
      · exact .inr rfl
    cases term with
    | ret v => exact .inr rfl
    | br l args => exact hj l args
    | condBr c t ta e ea =>
      dsimp only
      split
      · split
        · exact hj t ta
        · exact hj e ea
      · exact .inr rfl
      · exact .inr rfl
    | switch v ty d cases =>
      cases ty with
      | i w =>
        dsimp only
        split
        · exact hj _ _
        · exact .inr rfl
        · exact .inr rfl
      | ptr => exact .inr rfl
    | unreachable => exact .inr rfl

theorem runFuncCFG_fle {c₁ c₂ : CallOracle} (h : OFLe c₁ c₂) (fuel : Nat) (fn : MFunc)
    (args : Array RuntimeValue) (m : MemoryState) :
    FLe (runFuncCFG T c₁ fuel fn args m) (runFuncCFG T c₂ fuel fn args m) := by
  unfold runFuncCFG
  split
  · split
    · exact FLe.bind (runFrom_fle h _ _ _ _ _ _) fun _ => .inr rfl
    · exact .inr rfl
  · exact .inr rfl

/-! ## Finite approximation -/

/-- A bind of approximations converges when its parts do. -/
theorem bind_cont {α β : Type} {x : Nat → Interp α} {xL : Interp α} {f : Nat → α → Interp β}
    {fL : α → Interp β} (hx : xL ≠ .fail none → ∃ N, ∀ n, N ≤ n → x n = xL)
    (hf : ∀ a, fL a ≠ .fail none → ∃ N, ∀ n, N ≤ n → f n a = fL a)
    (hne : (xL >>= fL) ≠ .fail none) : ∃ N, ∀ n, N ≤ n → (x n >>= f n) = (xL >>= fL) := by
  cases xL with
  | ok a =>
    simp only [Interp.bind_ok] at hne ⊢
    obtain ⟨N₁, h1⟩ := hx (by simp)
    obtain ⟨N₂, h2⟩ := hf a hne
    exact ⟨max N₁ N₂, fun n hn => by rw [h1 n (by omega), Interp.bind_ok, h2 n (by omega)]⟩
  | ub op =>
    obtain ⟨N₁, h1⟩ := hx (by simp)
    exact ⟨N₁, fun n hn => by rw [h1 n hn]; rfl⟩
  | fail op =>
    have hop : (Interp.fail op : Interp α) ≠ .fail none := fun h => hne (by rw [h]; rfl)
    obtain ⟨N₁, h1⟩ := hx hop
    exact ⟨N₁, fun n hn => by rw [h1 n hn]; rfl⟩

/-- The questions to the limit oracle `L` that it answers are answered alike by the approximations
    from some index on. -/
def Stable (c : Nat → CallOracle) (L : CallOracle) : Prop :=
  ∀ s a m, L s a m ≠ .fail none → ∃ N, ∀ n, N ≤ n → c n s a m = L s a m

theorem const_cont {α : Type} {y : Interp α} : y ≠ .fail none → ∃ N : Nat, ∀ n : Nat, N ≤ n → y = y :=
  fun _ => ⟨0, fun _ _ => rfl⟩

theorem execOp_cont {c : Nat → CallOracle} {L : CallOracle} (hst : Stable c L) (o : MOp)
    (s : Regs × MemoryState) (hne : execOp T L o s ≠ .fail none) :
    ∃ N, ∀ n, N ≤ n → execOp T (c n) o s = execOp T L o s := by
  obtain ⟨regs, m⟩ := s
  cases o with
  | call x t f args =>
    simp only [execOp] at hne ⊢
    split
    · rename_i vs hvs
      rw [hvs] at hne
      exact bind_cont (hst _ _ _) (fun _ => const_cont) hne
    · exact ⟨0, fun _ _ => rfl⟩
  | callInd x t fp args =>
    simp only [execOp] at hne ⊢
    split
    · rename_i q vs hq hvs
      rw [hq, hvs] at hne
      simp only at hne ⊢
      split
      · rename_i s0 hs0
        rw [hs0] at hne
        exact bind_cont (hst _ _ _) (fun _ => const_cont) hne
      · exact ⟨0, fun _ _ => rfl⟩
    all_goals exact ⟨0, fun _ _ => rfl⟩
  | const _ ty _ => cases ty <;> exact ⟨0, fun _ _ => rfl⟩
  | binop _ _ ty _ _ => cases ty <;> exact ⟨0, fun _ _ => rfl⟩
  | icmp _ _ ty _ _ => cases ty <;> exact ⟨0, fun _ _ => rfl⟩
  | _ => exact ⟨0, fun _ _ => rfl⟩

theorem execOps_cont {c : Nat → CallOracle} {L : CallOracle} (hst : Stable c L) :
    ∀ (os : List MOp) (s : Regs × MemoryState), execOps T L os s ≠ .fail none →
      ∃ N, ∀ n, N ≤ n → execOps T (c n) os s = execOps T L os s
  | [], s, _ => ⟨0, fun _ _ => rfl⟩
  | o :: os, s, hne => by
    simp only [execOps_cons] at hne ⊢
    exact bind_cont (execOp_cont hst o s) (fun s' => execOps_cont hst os s') hne

theorem runFrom_cont {c : Nat → CallOracle} {L : CallOracle} (hst : Stable c L) (bs : List MBlock) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState),
      runFrom T L bs fuel ops term regs m ≠ .fail none →
      ∃ N, ∀ n, N ≤ n → runFrom T (c n) bs fuel ops term regs m = runFrom T L bs fuel ops term regs m
  | 0, _, _, _, _, _ => ⟨0, fun _ _ => rfl⟩
  | fuel + 1, ops, term, regs, m, hne => by
    simp only [runFrom] at hne ⊢
    refine bind_cont (execOps_cont hst ops (regs, m)) (fun s' hne' => ?_) hne
    obtain ⟨regs', m'⟩ := s'
    have hj : ∀ (l : String) (args : List MArg),
        (match blockOf bs l, args.mapM (fun a => regs' a.1) with
          | some b, some vs =>
            match bindInto regs' b.args vs with
            | some regs'' => runFrom T L bs fuel b.ops.toList b.term regs'' m'
            | none => .fail none
          | _, _ => .fail none) ≠ .fail none →
        ∃ N, ∀ n, N ≤ n →
          (match blockOf bs l, args.mapM (fun a => regs' a.1) with
            | some b, some vs =>
              match bindInto regs' b.args vs with
              | some regs'' => runFrom T (c n) bs fuel b.ops.toList b.term regs'' m'
              | none => .fail none
            | _, _ => .fail none) =
          (match blockOf bs l, args.mapM (fun a => regs' a.1) with
            | some b, some vs =>
              match bindInto regs' b.args vs with
              | some regs'' => runFrom T L bs fuel b.ops.toList b.term regs'' m'
              | none => .fail none
            | _, _ => .fail none) := by
      intro l args hjne
      split at hjne
      · rename_i b vs hb hvs
        try simp only [hb, hvs] at hjne ⊢
        split at hjne
        · rename_i regs'' hbi
          try simp only [hbi] at hjne ⊢
          exact runFrom_cont hst bs fuel _ _ _ _ hjne
        · exact absurd rfl hjne
      · exact absurd rfl hjne
    cases term with
    | ret v => exact ⟨0, fun _ _ => rfl⟩
    | br l args => exact hj l args hne'
    | condBr cnd t ta e ea =>
      dsimp only at hne' ⊢
      split at hne'
      · rename_i b hb
        try simp only [hb] at hne' ⊢
        by_cases hb1 : b = 1
        · simp only [hb1, ite_true] at hne' ⊢
          exact hj t ta hne'
        · simp only [hb1, ite_false] at hne' ⊢
          exact hj e ea hne'
      · exact ⟨0, fun _ _ => rfl⟩
      · exact absurd rfl hne'
    | switch v ty d cases =>
      cases ty with
      | i w =>
        dsimp only at hne' ⊢
        split at hne'
        · rename_i x hx
          try simp only [hx] at hne' ⊢
          exact hj _ _ hne'
        · exact ⟨0, fun _ _ => rfl⟩
        · exact absurd rfl hne'
      | ptr => exact ⟨0, fun _ _ => rfl⟩
    | unreachable => exact ⟨0, fun _ _ => rfl⟩

theorem runFuncCFG_cont {c : Nat → CallOracle} {L : CallOracle} (hst : Stable c L) (fuel : Nat)
    (fn : MFunc) (args : Array RuntimeValue) (m : MemoryState)
    (hne : runFuncCFG T L fuel fn args m ≠ .fail none) :
    ∃ N, ∀ n, N ≤ n → runFuncCFG T (c n) fuel fn args m = runFuncCFG T L fuel fn args m := by
  unfold runFuncCFG at hne ⊢
  split at hne
  · rename_i b more hbs
    try simp only [hbs] at hne ⊢
    split at hne
    · rename_i regs hregs
      try simp only [hregs] at hne ⊢
      exact bind_cont (runFrom_cont hst _ _ _ _ _ _) (fun _ => const_cont) hne
    · exact absurd rfl hne
  · exact absurd rfl hne

/-! ## The oracle of the runtime functions -/

theorem OFLe.trans {c₁ c₂ c₃ : CallOracle} (h₁ : OFLe c₁ c₂) (h₂ : OFLe c₂ c₃) : OFLe c₁ c₃ :=
  fun s a m => (h₁ s a m).trans (h₂ s a m)

/-- The functional that answers the four runtime symbols, the emitted `pg_inc` and `pg_dec` run
    with the oracle `c`, and the symbols of the compiled functions `fns` (symbol, fuel, function),
    run with `c`; every other symbol by the oracle `E`. -/
noncomputable def rcF (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (E : CallOracle) (c : CallOracle) : CallOracle := fun s a m =>
  if s = sym "pg_inc" then runFuncCFG T c (fi + 4) incFnLit a m
  else if s = sym "pg_dec" then runFuncCFG T c (fi + 6) decFnLit a m
  else if s = sym "pg_free" then pgFreeModel a m
  else if s = sym "pg_alloc" then pgAlloc a m
  else match fns.find? (fun q => q.1 == s) with
    | some q => runFuncCFG T c q.2.1 q.2.2 a m
    | none => E s a m

theorem rcF_mono {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} {c₁ c₂ : CallOracle}
    (h : OFLe c₁ c₂) : OFLe (rcF T fi fns E c₁) (rcF T fi fns E c₂) := by
  intro s a m
  simp only [rcF]
  by_cases h1 : s = sym "pg_inc"
  · simp only [if_pos h1]; exact runFuncCFG_fle h _ _ _ _
  simp only [if_neg h1]
  by_cases h2 : s = sym "pg_dec"
  · simp only [if_pos h2]; exact runFuncCFG_fle h _ _ _ _
  simp only [if_neg h2]
  split
  · exact .inr rfl
  split
  · exact .inr rfl
  split
  · exact runFuncCFG_fle h _ _ _ _
  · exact .inr rfl

theorem rcF_cont {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} {c : Nat → CallOracle}
    {L : CallOracle} (hst : Stable c L) (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState)
    (hne : rcF T fi fns E L s a m ≠ .fail none) :
    ∃ N, ∀ n, N ≤ n → rcF T fi fns E (c n) s a m = rcF T fi fns E L s a m := by
  simp only [rcF] at hne ⊢
  by_cases h1 : s = sym "pg_inc"
  · simp only [if_pos h1] at hne ⊢; exact runFuncCFG_cont hst _ _ _ _ hne
  simp only [if_neg h1] at hne ⊢
  by_cases h2 : s = sym "pg_dec"
  · simp only [if_pos h2] at hne ⊢; exact runFuncCFG_cont hst _ _ _ _ hne
  simp only [if_neg h2] at hne ⊢
  by_cases h3 : s = sym "pg_free"
  · simp only [if_pos h3] at hne ⊢; exact ⟨0, fun _ _ => trivial⟩
  simp only [if_neg h3] at hne ⊢
  by_cases h4 : s = sym "pg_alloc"
  · simp only [if_pos h4] at hne ⊢; exact ⟨0, fun _ _ => trivial⟩
  simp only [if_neg h4] at hne ⊢
  split at hne
  · rename_i q hq
    try simp only [hq]
    exact runFuncCFG_cont hst _ _ _ _ hne
  · exact ⟨0, fun _ _ => rfl⟩

/-- The iterates of `rcF` from the oracle that fails everywhere. -/
noncomputable def rcChain (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (E : CallOracle) : Nat → CallOracle
  | 0 => fun _ _ _ => .fail none
  | n + 1 => rcF T fi fns E (rcChain T fi fns E n)

theorem rcChain_step {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} : ∀ n, OFLe (rcChain T fi fns E n) (rcChain T fi fns E (n + 1))
  | 0 => fun _ _ _ => .inl rfl
  | n + 1 => rcF_mono (rcChain_step n)

theorem rcChain_le {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} {i : Nat} : ∀ j, i ≤ j → OFLe (rcChain T fi fns E i) (rcChain T fi fns E j)
  | 0, h => by
    obtain rfl : i = 0 := by omega
    exact fun _ _ _ => .inr rfl
  | j + 1, h => by
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (rcChain_le j (by omega)).trans (rcChain_step j)
    · obtain rfl : i = j + 1 := by omega
      exact fun _ _ _ => .inr rfl

/-- Defined answers of the iterates agree. -/
theorem rcChain_agree {fi i j : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    (hi : rcChain T fi fns E i s a m ≠ .fail none) (hj : rcChain T fi fns E j s a m ≠ .fail none) :
    rcChain T fi fns E i s a m = rcChain T fi fns E j s a m := by
  rcases Nat.le_total i j with h | h
  · rcases rcChain_le j h s a m with h1 | h1
    · exact absurd h1 hi
    · exact h1
  · rcases rcChain_le i h s a m with h1 | h1
    · exact absurd h1 hj
    · exact h1.symm

open Classical in
/-- The limit of the iterates: a defined answer of some iterate, else `fail none`. -/
noncomputable def rcLim (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (E : CallOracle) : CallOracle := fun s a m =>
  if h : ∃ n, rcChain T fi fns E n s a m ≠ .fail none then rcChain T fi fns E (Classical.choose h) s a m
  else .fail none

theorem rcLim_eq {fi n : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    (hn : rcChain T fi fns E n s a m ≠ .fail none) : rcLim T fi fns E s a m = rcChain T fi fns E n s a m := by
  have h : ∃ n, rcChain T fi fns E n s a m ≠ .fail none := ⟨n, hn⟩
  unfold rcLim
  rw [dif_pos h]
  exact rcChain_agree (Classical.choose_spec h) hn

theorem rcChain_le_lim {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} (n : Nat) : OFLe (rcChain T fi fns E n) (rcLim T fi fns E) := by
  intro s a m
  by_cases hn : rcChain T fi fns E n s a m = .fail none
  · exact .inl hn
  · exact .inr (rcLim_eq hn).symm

theorem rcLim_stable {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} : Stable (rcChain T fi fns E) (rcLim T fi fns E) := by
  intro s a m hne
  have h : ∃ n, rcChain T fi fns E n s a m ≠ .fail none := Classical.byContradiction fun hc =>
    hne (by unfold rcLim; rw [dif_neg hc])
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun n hn => ?_⟩
  rcases rcChain_le n hn s a m with h1 | h1
  · exact absurd h1 hk
  · rw [← h1]; exact (rcLim_eq hk).symm

/-- **The limit is a fixed point of `rcF`.** -/
theorem rcLim_fix {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState) :
    rcF T fi fns E (rcLim T fi fns E) s a m = rcLim T fi fns E s a m := by
  by_cases hd : rcLim T fi fns E s a m = .fail none
  · rw [hd]
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨N, hN⟩ := rcF_cont rcLim_stable s a m hne
    have h1 : rcChain T fi fns E (N + 1) s a m = rcF T fi fns E (rcLim T fi fns E) s a m := hN N (Nat.le_refl _)
    have h2 : rcChain T fi fns E (N + 1) s a m ≠ .fail none := by rw [h1]; exact hne
    exact h2 (by rw [← rcLim_eq h2]; exact hd)
  · have h : ∃ n, rcChain T fi fns E n s a m ≠ .fail none := Classical.byContradiction fun hc =>
      hd (by unfold rcLim; rw [dif_neg hc])
    obtain ⟨k, hk⟩ := h
    cases k with
    | zero => exact absurd rfl hk
    | succ k =>
      rw [rcLim_eq hk]
      rcases rcF_mono (rcChain_le_lim k) s a m with h1 | h1
      · exact absurd h1 hk
      · exact h1.symm

/-- **An oracle for the RC runtime functions and compiled functions exists**: one oracle that
    runs the emitted `pg_inc` and `pg_dec` (answering their recursive calls itself), the
    interpreter's models of `pg_free` and `pg_alloc`, and, at every other symbol of the list `fns`
    (its first entry), the compiled function with its fuel, all with the oracle itself. So the
    oracle hypotheses of the counted-heap theorems (`hinc`, `hdec`, `hfree`, `hcall`) and those of
    `callSpecC_of_decl` (`hfn`) can be met together. -/
theorem rcOracle_exists_fns (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (E : CallOracle) :
    ∃ call : CallOracle,
    (∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m) ∧
    (∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m) ∧
    (∀ args m, call (sym "pg_free") args m = pgFreeModel args m) ∧
    (∀ args m, call (sym "pg_alloc") args m = pgAlloc args m) ∧
    (∀ s q, s ≠ sym "pg_inc" → s ≠ sym "pg_dec" → s ≠ sym "pg_free" → s ≠ sym "pg_alloc" →
      fns.find? (fun q => q.1 == s) = some q → ∀ args m, call s args m = runFuncCFG T call q.2.1 q.2.2 args m) := by
  have h1 : sym "pg_dec" ≠ sym "pg_inc" := sym_ne (by decide)
  have h2 : sym "pg_free" ≠ sym "pg_inc" := sym_ne (by decide)
  have h3 : sym "pg_free" ≠ sym "pg_dec" := sym_ne (by decide)
  have h4 : sym "pg_alloc" ≠ sym "pg_inc" := sym_ne (by decide)
  have h5 : sym "pg_alloc" ≠ sym "pg_dec" := sym_ne (by decide)
  have h6 : sym "pg_alloc" ≠ sym "pg_free" := sym_ne (by decide)
  refine ⟨rcLim T fi fns E, fun a m => ?_, fun a m => ?_, fun a m => ?_, fun a m => ?_,
    fun s q hs1 hs2 hs3 hs4 hq a m => ?_⟩
  all_goals rw [← rcLim_fix]
  · simp [rcF]
  · simp [rcF, h1]
  · simp [rcF, h2, h3]
  · simp [rcF, h4, h5, h6]
  · simp only [rcF, if_neg hs1, if_neg hs2, if_neg hs3, if_neg hs4, hq]

/-- **An oracle for the RC runtime functions exists** (no compiled functions). -/
theorem rcOracle_exists (T : MTy → TypeAttr) (fi : Nat) : ∃ call : CallOracle,
    (∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m) ∧
    (∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m) ∧
    (∀ args m, call (sym "pg_free") args m = pgFreeModel args m) ∧
    (∀ args m, call (sym "pg_alloc") args m = pgAlloc args m) := by
  obtain ⟨call, h1, h2, h3, h4, -⟩ := rcOracle_exists_fns T fi [] (fun _ _ _ => .fail none)
  exact ⟨call, h1, h2, h3, h4⟩

end PureVeir.Proof
