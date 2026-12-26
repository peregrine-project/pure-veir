module

public import PureVeir.Proof.Arena.Mono

/-!
# The premise `hm` by an evaluation

`knotRC` is a limit, so it does not compute. `runG` is its computable form: one level for every call. A
returning run of `runM` gives the premise `hm` of the arena theorems (`hm_of_run`). `runA`: the same with the
allocator of the arena; its returning runs are runs of `knotA` (`knotA_of_run`), so the second alternative of
the end theorems is excluded.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain

/-- The run with `n` levels of calls and at most `F` blocks in each function. -/
def runG (al fr mu : AllocFn) (T : MTy → TypeAttr) (F : Nat) (t : List (ByteArray × MFunc)) : Nat → CallOracle
  | 0 => fun _ _ _ => .fail none
  | n + 1 => fun s a m =>
    if s = sym "pg_dec" then runFuncCFG T (runG al fr mu T F t n) (F + 6) decFnLit a m
    else if s = sym "pg_inc" then runFuncCFG T (runG al fr mu T F t n) (F + 4) incFnLit a m
    else if s = sym "pg_free" then fr a m
    else if s = sym "pg_alloc" then al a m
    else match t.find? (fun q => q.1 == s) with
      | some q => runFuncCFG T (runG al fr mu T F t n) F q.2 a m
      | none => if s = ovfSym then mu a m else .fail none

variable {al fr mu mu' : AllocFn} {T : MTy → TypeAttr} {F : Nat} {t : List (ByteArray × MFunc)}

theorem runG_le (hmu : ∀ a m, FLe (mu a m) (mu' a m)) :
    ∀ n, OFLe (runG al fr mu T F t n) (knotG al fr mu' (fun _ g => g) T F (fueled F t) n) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => .inl rfl
  | succ n ih =>
    have ih' : OFLe (runG al fr mu T F t n) (knotG al fr mu' (fun _ g => g) T F (fueled F t) (n + 1)) :=
      ih.trans (knotG_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ n))
    intro s a m
    rw [knotG_fix]
    simp only [runG, rcG]
    split
    · exact runFuncCFG_fle ih' _ _ _ _
    split
    · exact runFuncCFG_fle ih' _ _ _ _
    split
    · exact .inr rfl
    split
    · exact .inr rfl
    have hf : (fueled F t).find? (fun q => q.1 == s) =
        (t.find? fun q => q.1 == s).map fun q => (q.1, F, q.2) := by
      unfold fueled; rw [List.find?_map]; rfl
    simp only [extG, tabE, hf]
    cases t.find? (fun q => q.1 == s) with
    | some q => exact runFuncCFG_fle ih _ _ _ _
    | none =>
      dsimp only [Option.map]
      split
      · exact hmu a m
      · exact .inr rfl

/-- The run of the model. -/
def runM (T : MTy → TypeAttr) (F : Nat) (t : List (ByteArray × MFunc)) : Nat → CallOracle :=
  runG pgAlloc pgFreeModel ovfMulModel T F t

/-- **A returning evaluation gives the premise `hm`** of the arena theorems, with `j = 0` for the borrowing
    emitter and `j = 4` for the reuse emitter. -/
theorem hm_of_run {j n : Nat} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : runM T (F + j) t n s a m = .ok r) :
    ∃ fi f n r, @knotRC OvfRt.model T fi (fueled (f + j) t) n s a m = .ok r := by
  refine ⟨F + j, F, n, r, ?_⟩
  letI : OvfRt := OvfRt.model
  rw [← knotG_model]
  have := runG_le (al := pgAlloc) (fr := pgFreeModel) (mu := ovfMulModel) (mu' := ovfRt) (T := T)
    (F := F + j) (t := t) (fun a m => .inr (ovfRt_model a m).symm) n s a m
  rw [show runG pgAlloc pgFreeModel ovfMulModel T (F + j) t n s a m = .ok r from h] at this
  rcases this with h | h
  · cases h
  · exact h.symm

end PureVeir.Proof.Arena
