module

public import PureVeir.Proof.Gate.TextLit
public import PureVeir.Proof.ArrFront.ProgA
public import PureVeir.Proof.RcTag.Knot
public import PureVeir.Proof.Gate.Syms
import all PureVeir.Compiler.Mlir
import all PureVeir.Compiler.NatTag
import all PureVeir.Compiler.ArrMain
import all Init.Prelude
import all Init.Core
import all Init.Meta.Defs
import all Init.Data.Repr
import all Init.Data.Char.Basic
import all Init.Data.ToString.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic

/-!
# The fixed functions pass the checks of the text

The builtins on numbers and words, the functions of arrays and `pg_apply_1` are fixed text, so each check on them is a
computation. `fnTyB_mono`: the types hold in every table that has the runtime functions.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam Sigs fnTyB blockTyB opTyB opCallB argsTyB sgRt sgRC sgOf ptrN)
open PureVeir.Proof.Loop
open PureVeir.Proof.RcTag (tagOK)
open PureVeir.Proof.RcMain.ArrF (arrMem)

/-- The signatures of the runtime functions and, with `x` (the functions of arrays), of the two that make room. -/
def sgE (x : Bool) (s : ByteArray) : Option (List MTy × MTy) :=
  match sgRt s with
  | some x => some x
  | none =>
    if x && decide (s = sym "pg_arr_excl" ∨ s = sym "pg_bytes_excl") then some ([.ptr, .i 64], .ptr)
    else (rtExterns.find? (fun e => sym e.name == s)).map fun e => (e.params, e.ret)

/-- A call of the function itself. -/
def isSelf (f : String) : MOp → Bool
  | .call _ _ g _ => g == f
  | _ => false

/-- **What the checks ask of a fixed function.** -/
def finB (sg : Sigs) (fn : MFunc) : Bool :=
  fn.name != "pg_dec" && fn.blocks.all (fun b => b.ops.toList.all fun o => !isSelf fn.name o) && !(inlineDec fn).blocks.isEmpty && inlOK fn &&
  fnTyB sg (inlineDec fn) && fnTyB sg (RcTag.tagFn true (inlineDec fn)) && tagOK (inlineDec fn) &&
  decide ((RcTag.tagFn true (inlineDec fn)).name = fn.name ∧ (RcTag.tagFn true (inlineDec fn)).params = fn.params ∧
    (RcTag.tagFn true (inlineDec fn)).ret = fn.ret) && !(RcTag.tagFn true (inlineDec fn)).blocks.isEmpty

/-- One parameter is a pointer, and then so is the result. -/
def oneB (fn : MFunc) : Bool := decide (fn.params.length ≠ 1) || (decide (fn.params = [.ptr]) && decide (fn.ret = .ptr))

theorem prims_fin : natPrimsC.all (fun f => match primLit f with
    | some fn => finB ⟨sgE false, false, fun _ => false⟩ fn && oneB fn && fn.name == mangle (nameStr f)
    | none => false) = true := by decide +kernel

theorem arrs_fin : (ArrFn.exclFn :: BytFn.exclFn :: arrMem.map (·.code)).all (fun fn =>
    finB ⟨sgE true, false, fun _ => false⟩ fn && oneB fn) = true := by decide +kernel

theorem arrs_name : arrMem.all (fun e => e.code.name == mangle (nameStr e.name) &&
    decide (e.code.params = List.replicate e.ps.length .ptr) && decide (e.code.ret = .ptr)) = true := by decide +kernel

theorem excl_sig : ArrFn.exclFn.name = "pg_arr_excl" ∧ BytFn.exclFn.name = "pg_bytes_excl" ∧
    ArrFn.exclFn.params = [.ptr, .i 64] ∧ BytFn.exclFn.params = [.ptr, .i 64] ∧ ArrFn.exclFn.ret = .ptr ∧
    BytFn.exclFn.ret = .ptr := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The builtins with a form on tagged words are no functions of reset and reuse and no closures. -/
theorem tagPrims_ok : natTagPrims.all (fun g => !rtSym (mangle (nameStr g)) &&
    !"._clo".toList.isSuffixOf (mangle (nameStr g)).toList) = true := by decide +kernel

theorem apply_fin : finB ⟨sgRt, true, fun _ => false⟩ applyRCLit = true := by decide +kernel

end PureVeir.Proof.RcMain.Gate
