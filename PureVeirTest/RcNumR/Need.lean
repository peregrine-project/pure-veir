import PureVeirTest.RcNumR.Prem
import PureVeir.Proof.RcRet.Need

/-!
# The premises of the returning corollary, evaluated

`rcFrontP_returns` has the premises of `rcFrontP_big` with two more: the bytes `needF` of the λpure run, and a memory that has
them. `needP` evaluates all of them for a closed program, in a memory whose limit is `nextBase` and exactly these bytes, and
checks that VeIR's run returns there as `RunFreed` says. `two64_*`: the premises on the source of one small program, by the
kernel.

These are evaluations with the model `kernelOracle` of the kernels, not proofs.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain
open PureVeirTest.RcNumAlloc (eN)
open PureVeirTest.Loop (linkL bad)
open PureVeir.Proof.RcRet (needCall needF needF_of)

namespace PureVeirTest.RcNumR

/-- The bytes of the λpure run at the fuel `n`. -/
def bytesP (n : Nat) (ds : List (Decl .impure)) (root : Name) : Nat := needCall (progC (srcD eN root ds)) n root []

/-- The premises, with the memory of exactly the bytes of the run, and the run in this memory. -/
def needP (ds : List (Decl .impure)) (root : Name) (K : Kd) (lp on : Bool) (k : Nat) :
    Except String (List (String × Bool)) := do
  let l ← premP ds root K lp on false k
  let (_, D) ← modP ds root K false
  let (ctx, mop) ← parseModule (linkL lp false on D).module.print
  let b := (MemoryState.ofModule (envP ctx mop) heapLimit).nextBase
  let a := bytesP 100000 ds root
  let r ← runP (linkL lp false on D) root (b + a)
  return l ++ [("bytes", decide (a < 2 ^ 64)), ("room", decide (b + a ≤ 2 ^ 64)), ("exact", runOKP r k)]

/-- What fails, at the options of the command. -/
def badN (ds : List (Decl .impure)) (root : Name) (k : Nat) : List String := bad (needP ds root .br true true k)

-- the concrete programs: a list whose cells are used again, with a result above `2^63`; 30!
#guard 2 ^ 63 < cellT && 2 ^ 63 < factT
#guard badN cellDs ``cellT cellT == []
#guard badN factDs ``factT factT == []
#guard badN crossDs ``crossT crossT == []
#guard badN edgeAboveDs ``edgeAboveT edgeAboveT == []
#guard badN modLessDs ``modLessT modLessT == []
#guard badN twoDs ``twoT twoT == []

-- a run with a closure is not covered: it needs `2^64` bytes by definition, although it returns
#guard decide (2 ^ 64 ≤ bytesP 100000 closDs ``closT)

/-! ## The premises on the source, by the kernel -/

/-- `main := 2^32 * 2^32` -/
def two64P : List (Decl .impure) :=
  [decl PureVeirTest.RcNumAlloc.mainN [] (.let (lt 1 (nat 4294967296)) <| .let (lt 2 (app2 ``Nat.mul 1 1)) <| .return (v 2))]

theorem two64_run : callDecl (progFull two64P) 10 PureVeirTest.RcNumAlloc.mainN [] = .ok (.num (2 ^ 64)) := by rfl
theorem two64_budget : BudgetS eN PureVeirTest.RcNumAlloc.mainN two64P := budgetB_sound (n := 10) (by decide +kernel)
theorem two64_need : needF (progC (srcD eN PureVeirTest.RcNumAlloc.mainN two64P)) PureVeirTest.RcNumAlloc.mainN [] =
    some (bytesP 10 two64P PureVeirTest.RcNumAlloc.mainN) :=
  needF_of (n := 10) (w := .num (2 ^ 64)) (isNum_sound (by decide +kernel)) rfl (by decide +kernel)

#guard badN two64P PureVeirTest.RcNumAlloc.mainN (2 ^ 64) == []

end PureVeirTest.RcNumR
