module

public import PureVeir.Proof.RCPass
public import PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# The pass with borrowed parameters changes no value

The owned-only `PureVeir.Proof.RCPass` for `rcCodeB`: the pass with borrowed parameters only inserts `inc`
and `dec` instructions (`eraseRC_rcCodeB`, for every context, borrowed set and owned set),
so the program it produces and its input have the same erasure (`eraseProg_rcProgB`), and the
value of a program after the pass is the value before it (`evalDecl_rcProgB`, under the owned-only
hypotheses `PrimErase`, `NoRC`), for every borrow signature.
-/

@[expose] public section

namespace PureVeir.Proof.RCBorrowPass

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RC
open PureVeir.Compiler.RCB PureVeir.Proof.RCPass

theorem eraseRC_settleB (C : CtxB) (Δ need : List FVarId) (k : Code .impure) :
    eraseRC (settleB C Δ need k) = eraseRC k := by
  unfold settleB; rw [eraseRC_decs, eraseRC_incs, eraseRC_incs]

theorem eraseRC_rcCodeB (C : CtxB) (Δ : List FVarId) : (c : Code .impure) →
    eraseRC (rcCodeB C Δ c) = eraseRC c
  | .let d k => by
    rw [rcCodeB, eraseRC_incs, eraseRC, eraseRC]
    congr 1
    dsimp only
    rw [eraseRC_initAfter]
    repeat' split
    all_goals first
      | rw [eraseRC_mkDec, eraseRC_decs, eraseRC_rcCodeB]
      | rw [eraseRC_mkInc, eraseRC_decs, eraseRC_rcCodeB]
      | rw [eraseRC_decs, eraseRC_rcCodeB]
  | .jp d k => by
    rw [rcCodeB, eraseRC, eraseRC, funWith_funWith, eraseRC_rcCodeB, funWith_value, eraseRC_decs,
      eraseRC_rcCodeB]
  | .jmp j args => by rw [rcCodeB, eraseRC_settleB]
  | .cases cs => by
    rw [rcCodeB]
    conv => rhs; rw [eraseRC]
    apply eraseRC_cases_attach
    intro ⟨a, h⟩
    dsimp only
    rw [altWith_getCode, altWith_altWith, eraseRC_decs, eraseRC_rcCodeB]
  | .return x => by rw [rcCodeB, eraseRC_settleB]
  | .unreach ty => by rw [rcCodeB] <;> simp
  | .uset x i y k h => by rw [rcCodeB, eraseRC, eraseRC, eraseRC_decs, eraseRC_rcCodeB]
  | .sset x i off y ty k h => by rw [rcCodeB, eraseRC, eraseRC, eraseRC_decs, eraseRC_rcCodeB]
  | .fun d k h => by cases h
  | .oset x i y k h => by rw [rcCodeB] <;> simp
  | .setTag x i k h => by rw [rcCodeB] <;> simp
  | .inc x n c p k h => by rw [rcCodeB] <;> simp
  | .dec x n c p o k h => by rw [rcCodeB] <;> simp
  | .del x k h => by rw [rcCodeB] <;> simp
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem eraseDecl_rcDeclB (P : IProg) (S : Sig) (d : Decl .impure) (init projB : Bool) :
    eraseDecl (rcDeclB P S d init projB) = eraseDecl d := by
  unfold rcDeclB eraseDecl
  cases hv : d.value with
  | code b => simp only [eraseRC_decs, eraseRC_rcCodeB]
  | extern e => simp only [hv]

/-- The program of the pass with borrowed parameters and its input have the same erasure. -/
theorem eraseProg_rcProgB (P : IProg) (S : Sig) (init projB : Bool) :
    eraseProg (rcProgB P S init projB) = eraseProg P := by
  unfold eraseProg rcProgB
  congr 1
  funext f
  cases h : P.decl? f <;> simp [h, eraseDecl_rcDeclB]

theorem primErase_rcProgB {P : IProg} (h : PrimErase P) (S : Sig) (init projB : Bool) :
    PrimErase (rcProgB P S init projB) := ⟨h.prims⟩

/-- **The value of a program after the pass with borrowed parameters is the value before it** (up to
    the erasure of `inc`/`dec` in the bodies of join points inside the value), for every borrow
    signature `S`: the inserted `inc` and `dec` instructions are no-ops of `evalCode`, and the pass
    inserts nothing else. -/
theorem evalDecl_rcProgB {P : IProg} (hP : PrimErase P) (hno : NoRC P) (S : Sig) (init projB : Bool)
    {n : Nat} {main : Name} {v : IVal} (h : evalDecl (rcProgB P S init projB) n main = .ok v) :
    evalDecl P n main = .ok (eraseVal v) := by
  have hE := (erase_aux (rcProgB P S init projB) (primErase_rcProgB hP S init projB) n).1
  rw [eraseProg_rcProgB, eraseProg_of_noRC hno] at hE
  unfold evalDecl at h ⊢
  have hd : (rcProgB P S init projB).decl? main = (P.decl? main).map (rcDeclB P S · init projB) := rfl
  rw [hd] at h
  revert h
  cases hpm : P.decl? main with
  | none => intro h; cases h
  | some d =>
    intro h
    simp only [Option.map_some] at h
    have hed := hno main d hpm
    unfold rcDeclB at h
    unfold eraseDecl at hed
    cases hv : d.value with
    | extern e => simp only [hv] at h; cases h
    | code b =>
      simp only [hv] at h hed
      have hb : eraseRC b = b := by
        have := congrArg Decl.value hed
        simp only [hv, DeclValue.code.injEq] at this
        exact this
      simp only [hv] at h ⊢
      split at h
      next hp =>
        have := hE _ _ _ h
        rw [eraseRC_decs, eraseRC_rcCodeB, hb] at this
        rw [if_pos hp]
        exact this
      next hp => cases h; rw [if_neg hp]; rfl

end PureVeir.Proof.RCBorrowPass
