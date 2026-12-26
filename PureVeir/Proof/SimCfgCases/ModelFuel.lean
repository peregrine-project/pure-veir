module

public import PureVeir.Proof.KnotRt
public import PureVeir.Proof.RCOracle

/-!
# The model's fuel: monotonicity in the owned-only order

The runtime-contract out of memory is the Lean-runtime model `knotCall2SE` failing at every fuel. The run-level
statement (lean-to-lambdabox `Middle/Contract/RunOOM.lean`) needs the converse transfer, that such
a failure is a failure of VeIR's run (`ModelAdequate`). A route to it is the owned-only order on results
(`FLe`, `fail none` below everything; `RCOracle.lean`) and its convergence of oracles (`Stable`,
`runFrom_cont`): if the model's iterates converge to VeIR's run, a run that does not fail is the
model's result at a large fuel. This file proves the first part, that the iterates increase:

* `runFuncCFG_fuel_fle`: more block fuel gives the same result or the smaller fuel runs out
  (`runFrom_fuel`);
* `applyOneBody_fle`, `applyOneFn_fle` (and `applyOneBodyP_fle`, `applyOneFnP_fle` for the
  repaired model `applyOneFnP` of the knot): the model of `pg_apply_1` is monotone in the oracle;
* `knotStep`, `knotCall2SE_succ`: one level of the model as a functional of the level below;
  `knotStep_fle`: it is monotone in the oracle and the block fuel;
* `knotCall2SE_fle`: the model at fuel `k` is below the model at `k + 1` (`OFLe`), and
  `knotCall2SE_fle_add`: below every larger fuel; `knotCall2SE_ok_add`: a result of the model
  stays its result at every larger fuel.

What remains for `ModelAdequate`: that the iterates converge to VeIR's
run of the module (`Stable` with the limit `interpretSym M` at the calls of the run), which needs
the guards of the model (`GlobalsOK`, `ArgsFitM`, `RsConform`) along VeIR's run and the link of
`runFuncCFG` with VeIR's `interpretFunction` in the order `FLe`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr}

theorem FLe.refl {α : Type} (x : Interp α) : FLe x x := .inr rfl

/-- **More block fuel**: the run of a function with `fuel` runs out (`fail none`) or is the run
with `fuel + k`. -/
theorem runFuncCFG_fuel_fle (T : MTy → TypeAttr) (call : CallOracle) (fuel k : Nat) (fn : MFunc)
    (args : Array RuntimeValue) (m : MemoryState) :
    FLe (runFuncCFG T call fuel fn args m) (runFuncCFG T call (fuel + k) fn args m) := by
  unfold runFuncCFG
  split
  · split
    · exact FLe.bind (runFrom_fuel T call _ fuel k _ _ _ _) fun _ => FLe.refl _
    · exact FLe.refl _
  · exact FLe.refl _

/-- The model of `pg_apply_1`'s body is monotone in the oracle. -/
theorem applyOneBody_fle {c₁ c₂ : CallOracle} (h : OFLe c₁ c₂) (ty16 tyPtr : TypeAttr)
    (c x : Pointer) (m : MemoryState) :
    FLe (applyOneBody c₁ ty16 tyPtr c x m) (applyOneBody c₂ ty16 tyPtr c x m) := by
  unfold applyOneBody
  refine FLe.bind (FLe.refl _) fun v => ?_
  split
  · refine FLe.bind (FLe.refl _) fun v => ?_
    split
    · split
      · exact FLe.refl _
      · refine FLe.bind (FLe.refl _) fun p => ?_
        refine FLe.bind (FLe.refl _) fun m₁ => ?_
        refine FLe.bind (FLe.refl _) fun m₂ => ?_
        refine FLe.bind (FLe.refl _) fun v => ?_
        split
        · split
          · refine FLe.bind (h _ _ _) fun r => ?_
            exact FLe.refl _
          · exact FLe.refl _
        · exact FLe.refl _
    · exact FLe.refl _
  · exact FLe.refl _

/-- The model of `pg_apply_1` is monotone in the oracle. -/
theorem applyOneFn_fle {c₁ c₂ : CallOracle} (h : OFLe c₁ c₂) (ty16 tyPtr : TypeAttr)
    (args : Array RuntimeValue) (m : MemoryState) :
    FLe (applyOneFn c₁ ty16 tyPtr args m) (applyOneFn c₂ ty16 tyPtr args m) := by
  unfold applyOneFn
  split
  · exact FLe.bind (applyOneBody_fle h _ _ _ _ _) fun _ => FLe.refl _
  · exact FLe.refl _

/-- The repaired model of `pg_apply_1`'s body (`applyOneBodyP`) is monotone in the oracle. -/
theorem applyOneBodyP_fle {c₁ c₂ : CallOracle} (h : OFLe c₁ c₂) (ty16 tyPtr : TypeAttr)
    (c : Pointer) (x : LLVM.Ptr) (m : MemoryState) :
    FLe (RtHandlers.applyOneBodyP c₁ ty16 tyPtr c x m)
      (RtHandlers.applyOneBodyP c₂ ty16 tyPtr c x m) := by
  unfold RtHandlers.applyOneBodyP
  refine FLe.bind (FLe.refl _) fun v => ?_
  split
  · refine FLe.bind (FLe.refl _) fun v => ?_
    split
    · split
      · exact FLe.refl _
      · refine FLe.bind (FLe.refl _) fun p => ?_
        refine FLe.bind (FLe.refl _) fun m₁ => ?_
        refine FLe.bind (FLe.refl _) fun m₂ => ?_
        refine FLe.bind (FLe.refl _) fun v => ?_
        split
        · split
          · refine FLe.bind (h _ _ _) fun r => ?_
            exact FLe.refl _
          · exact FLe.refl _
        · exact FLe.refl _
    · exact FLe.refl _
  · exact FLe.refl _

/-- The repaired model of `pg_apply_1` (`applyOneFnP`) is monotone in the oracle. -/
theorem applyOneFnP_fle {c₁ c₂ : CallOracle} (h : OFLe c₁ c₂) (ty16 tyPtr : TypeAttr)
    (args : Array RuntimeValue) (m : MemoryState) :
    FLe (RtHandlers.applyOneFnP c₁ ty16 tyPtr args m)
      (RtHandlers.applyOneFnP c₂ ty16 tyPtr args m) := by
  unfold RtHandlers.applyOneFnP
  split
  · exact FLe.bind (applyOneBodyP_fle h _ _ _ _ _) fun _ => FLe.refl _
  all_goals exact FLe.refl _

open Classical in
/-- **One level of the model**: `knotCall2SE` at `k + 1` from the oracle `c` of level `k`, with
    block fuel `j` (`knotCall2SE_succ`). -/
noncomputable def knotStep (T : MTy → TypeAttr) (E : CallOracle) (fns : List MFunc)
    (c : CallOracle) (j : Nat) : CallOracle := fun s a m =>
  if s = sym "pg_alloc" then pgAlloc a m
  else if s = sym "pg_apply_1" then
    match RtHandlers.applyOneFnP c (T (.i 16)) (T .ptr) a m with
    | .ok (m', rs) => if RsConform T .ptr rs then .ok (m', rs) else .fail none
    | x => x
  else match fns.find? (fun fn => sym fn.name == s) with
    | some fn =>
      if GlobalsOK m ∧ ArgsFitM T fn a then
        match runFuncCFG T c j fn a m with
        | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
        | x => x
      else .fail none
    | none => rtCall T E s a m

theorem knotCall2SE_succ (T : MTy → TypeAttr) (E : CallOracle) (fns : List MFunc) (k : Nat) :
    knotCall2SE T E fns (k + 1) = knotStep T E fns (knotCall2SE T E fns k) k := by
  funext s a m
  simp only [knotCall2SE, knotStep]
  rfl

/-- **One level of the model is monotone** in the oracle and the block fuel. -/
theorem knotStep_fle {E : CallOracle} {fns : List MFunc} {c₁ c₂ : CallOracle} (h : OFLe c₁ c₂)
    (j : Nat) : OFLe (knotStep T E fns c₁ j) (knotStep T E fns c₂ (j + 1)) := by
  intro s a m
  simp only [knotStep]
  split
  · exact FLe.refl _
  · split
    · rcases applyOneFnP_fle h (T (.i 16)) (T .ptr) a m with hx | hx
      · rw [hx]; exact .inl rfl
      · rw [hx]; exact FLe.refl _
    · split
      · split
        · rename_i fn _ _
          rcases (runFuncCFG_fle h j fn a m).trans (runFuncCFG_fuel_fle T c₂ j 1 fn a m) with
            hx | hx
          · rw [hx]; exact .inl rfl
          · rw [hx]; exact FLe.refl _
        · exact FLe.refl _
      · exact FLe.refl _

/-- **The model at fuel `k` is below the model at `k + 1`** (in the owned-only order: its result is
    `fail none` or the result at `k + 1`). -/
theorem knotCall2SE_fle (T : MTy → TypeAttr) (E : CallOracle) (fns : List MFunc) :
    ∀ k, OFLe (knotCall2SE T E fns k) (knotCall2SE T E fns (k + 1))
  | 0 => by
    intro s a m
    simp only [knotCall2SE]
    split
    · exact FLe.refl _
    · exact .inl rfl
  | k + 1 => by
    rw [knotCall2SE_succ T E fns (k + 1), knotCall2SE_succ T E fns k]
    exact knotStep_fle (knotCall2SE_fle T E fns k) k

/-- The model at fuel `k` is below the model at every larger fuel. -/
theorem knotCall2SE_fle_add (T : MTy → TypeAttr) (E : CallOracle) (fns : List MFunc) (k : Nat) :
    ∀ j s a m, FLe (knotCall2SE T E fns k s a m) (knotCall2SE T E fns (k + j) s a m)
  | 0, _, _, _ => FLe.refl _
  | j + 1, s, a, m => (knotCall2SE_fle_add T E fns k j s a m).trans
      (knotCall2SE_fle T E fns (k + j) s a m)

/-- **A result of the model stays its result at every larger fuel.** -/
theorem knotCall2SE_ok_add {T : MTy → TypeAttr} {E : CallOracle} {fns : List MFunc} {k : Nat}
    {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : knotCall2SE T E fns k s a m = .ok r) (j : Nat) :
    knotCall2SE T E fns (k + j) s a m = .ok r := by
  rcases knotCall2SE_fle_add T E fns k j s a m with h' | h'
  · rw [h] at h'; cases h'
  · rw [← h', h]

end PureVeir.Proof
