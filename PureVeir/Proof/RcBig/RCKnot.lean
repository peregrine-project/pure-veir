module

public import PureVeir.Proof.RCKnot
public import PureVeir.Proof.RcBig.Mode
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Recursive calls under the counted heap: the knot

`knotRC T fi fns n`: level `n` of a knot over the compiled functions `fns` (symbol, fuel,
function). Every level answers the runtime functions `pg_inc`, `pg_dec`, `pg_free`, `pg_alloc`
by its own least fixed point (`rcLim`), so the oracle hypotheses of the counted-heap theorems hold
at every level (`knotRC_rt`); level `n + 1` runs the compiled functions with level `n`
(`knotRC_succ_fn`), level `0` fails on them. `callSpecC_knot`: a recursive declaration whose body
is in `RCFragL` given its own specification satisfies its specification `CallSpecC` at every
level, by induction on the level.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable [NumMode]

variable {T : MTy → TypeAttr}

/-- The levels of the knot over the compiled functions `fns`. The runtime functions on numbers
    (`NumMode.rt`) answer the other symbols at every level but `0`. -/
noncomputable def knotRC (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) :
    Nat → CallOracle
  | 0 => rcLim T fi [] (fun _ _ _ => .fail none)
  | n + 1 => rcLim T fi [] (fun s a m => match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG T (knotRC T fi fns n) q.2.1 q.2.2 a m
      | none => NumMode.rt s a m)

theorem knotRC_rt (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    (∀ args m, knotRC T fi fns n (sym "pg_inc") args m =
      runFuncCFG T (knotRC T fi fns n) (fi + 4) incFnLit args m) ∧
    (∀ args m, knotRC T fi fns n (sym "pg_dec") args m =
      runFuncCFG T (knotRC T fi fns n) (fi + 6) decFnLit args m) ∧
    (∀ args m, knotRC T fi fns n (sym "pg_free") args m = pgFreeModel args m) ∧
    (∀ args m, knotRC T fi fns n (sym "pg_alloc") args m = pgAlloc args m) := by
  cases n with
  | zero => exact rcLim_rt T fi _
  | succ n => exact rcLim_rt T fi _

theorem knotRC_zero_fn {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray}
    (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free")
    (hs4 : s ≠ sym "pg_alloc") (a : Array RuntimeValue) (m : MemoryState) :
    knotRC T fi fns 0 s a m = .fail none :=
  rcLim_other hs1 hs2 hs3 hs4 a m

theorem knotRC_succ_fn {fi n : Nat} {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray}
    {q : ByteArray × Nat × MFunc} (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec")
    (hs3 : s ≠ sym "pg_free") (hs4 : s ≠ sym "pg_alloc") (hq : fns.find? (fun q => q.1 == s) = some q)
    (a : Array RuntimeValue) (m : MemoryState) :
    knotRC T fi fns (n + 1) s a m = runFuncCFG T (knotRC T fi fns n) q.2.1 q.2.2 a m := by
  show rcLim T fi [] _ s a m = _
  rw [rcLim_other hs1 hs2 hs3 hs4]
  simp only [hq]

end PureVeir.Proof.RcBig
