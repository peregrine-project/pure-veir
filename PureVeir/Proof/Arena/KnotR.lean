module

public import PureVeir.Proof.Arena.SoundF
public import PureVeir.Proof.RcBorrow.DecN
public import PureVeir.Proof.InlineDec.DecPair
public import PureVeir.Proof.RcMain.ProgCheckP
import all Veir.Interpreter.Memory

/-!
# The knot over a runtime with number objects

`knotR al fr rt ent`: the knot `knotG` with two changes. `pg_dec` is the function that frees numbers (`decFnNLit`),
and a symbol that is not in the table is answered by the runtime `rt`, not only the product of machine words.

* `wAl w`, `wFree`, `wEnt w`: allocation, freeing and the change of `pg_apply_1` in the world `w`.
* `knotWR rt`: the knots of the worlds, with the runtime `rt w` in the world `w`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.RtHandlers PureVeir.Proof.Ren
open PureVeir.Proof.RcMain

variable {T : MTy → TypeAttr}

section
variable [DecC]

/-- `rcG` with the `pg_dec` of the class; without a choice the one that frees numbers. -/
noncomputable def rcGR (al fr : AllocFn) (T : MTy → TypeAttr) (fi : Nat) (E : CallOracle) (c : CallOracle) :
    CallOracle := fun s a m =>
  if s = sym "pg_dec" then runFuncCFG T c (fi + 6) DecC.code a m
  else if s = sym "pg_inc" then runFuncCFG T c (fi + 4) incFnLit a m
  else if s = sym "pg_free" then fr a m
  else if s = sym "pg_alloc" then al a m
  else E s a m

variable {al fr : AllocFn} {fi : Nat} {E : CallOracle}

theorem rcGR_mono {c₁ c₂ : CallOracle} (h : OFLe c₁ c₂) : OFLe (rcGR al fr T fi E c₁) (rcGR al fr T fi E c₂) := by
  intro s a m
  unfold rcGR
  split
  · exact runFuncCFG_fle h _ _ _ _
  split
  · exact runFuncCFG_fle h _ _ _ _
  · exact .inr rfl

theorem rcGR_cont {c : Nat → CallOracle} {L : CallOracle} (hst : Stable c L) (s : ByteArray)
    (a : Array RuntimeValue) (m : MemoryState) (hne : rcGR al fr T fi E L s a m ≠ .fail none) :
    ∃ N, ∀ n, N ≤ n → rcGR al fr T fi E (c n) s a m = rcGR al fr T fi E L s a m := by
  unfold rcGR at hne ⊢
  by_cases h1 : s = sym "pg_dec"
  · simp only [if_pos h1] at hne ⊢; exact runFuncCFG_cont hst _ _ _ _ hne
  simp only [if_neg h1] at hne ⊢
  by_cases h2 : s = sym "pg_inc"
  · simp only [if_pos h2] at hne ⊢; exact runFuncCFG_cont hst _ _ _ _ hne
  simp only [if_neg h2] at hne ⊢
  exact ⟨0, fun _ _ => trivial⟩

/-- The functions of the table with the oracle `c`, changed by `ent`; without one, the runtime `rt`. -/
noncomputable def tabR (T : MTy → TypeAttr) (rt : CallOracle) (ent : ByteArray → AllocFn → AllocFn)
    (fns : List (ByteArray × Nat × MFunc)) (c : CallOracle) : CallOracle := fun s a m =>
  match fns.find? (fun q => q.1 == s) with
  | some q => ent s (runFuncCFG T c q.2.1 q.2.2) a m
  | none => rt s a m

/-- The oracle for the functions of the table and of the runtime, over the knot `k` of the level below. -/
noncomputable def knotR (al fr : AllocFn) (rt : CallOracle) (ent : ByteArray → AllocFn → AllocFn) (T : MTy → TypeAttr)
    (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) : Nat → CallOracle
  | 0 => limF (rcGR al fr T fi fun _ _ _ => .fail none)
  | n + 1 => limF (rcGR al fr T fi (tabR T rt ent fns (knotR al fr rt ent T fi fns n)))

/-- The oracle for the functions of the table at a level. -/
noncomputable def extR (al fr : AllocFn) (rt : CallOracle) (ent : ByteArray → AllocFn → AllocFn) (T : MTy → TypeAttr)
    (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) : Nat → CallOracle
  | 0 => fun _ _ _ => .fail none
  | n + 1 => tabR T rt ent fns (knotR al fr rt ent T fi fns n)

variable {rt : CallOracle} {ent : ByteArray → AllocFn → AllocFn} {fns : List (ByteArray × Nat × MFunc)}

theorem knotR_eq (n : Nat) : knotR al fr rt ent T fi fns n = limF (rcGR al fr T fi (extR al fr rt ent T fi fns n)) := by
  cases n <;> rfl

theorem knotR_fix (n : Nat) (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState) :
    knotR al fr rt ent T fi fns n s a m =
      rcGR al fr T fi (extR al fr rt ent T fi fns n) (knotR al fr rt ent T fi fns n) s a m := by
  rw [knotR_eq]
  exact (limF_fix rcGR_mono rcGR_cont s a m).symm

end

/-! ## The worlds -/

/-- The allocator of a world. -/
def wAl : W → AllocFn
  | none => pgAlloc
  | some c => padAlloc c gapQ

/-- The change of `pg_apply_1` in a world. -/
def wEnt [NumB] : W → ByteArray → AllocFn → AllocFn
  | none => fun _ g => g
  | some c => fun s g => if s = sym "pg_apply_1" then gapAppN c g else g

/-- **The knots of the worlds**, with the runtime `rt w` in the world `w`. -/
noncomputable def knotWR [NumB] (rt : W → CallOracle) (T : MTy → TypeAttr) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) (n : Nat) : W → CallOracle := fun w =>
  knotR (wAl w) wFree (rt w) (wEnt w) T fi fns n

/-- The numbers are the objects of the run with an index of `K` or more. -/
@[reducible] def numB (K : Nat) : NumB := ⟨some K⟩

end PureVeir.Proof.Arena
