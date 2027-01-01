import PureVeirTest.Used.Harness
import PureVeirTest.RcNumR.ModRuns

/-!
# The part of the module of the command's emitter

The module is `linkL lp alc on (dirMod d ap inlineDec C)` with `C` the output of `emitR`: borrowed arguments, reset and reuse,
the number runtime with its own allocator. `rowP`: over the plain allocator, the module of
`rcFrontP_returns_start_of_budget`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity
open PureVeirTest.RcMain PureVeirTest.RcNumR.ModRuns

namespace PureVeirTest.Used

def rootC : Name := `PureVeirTest.Used.main

/-- The number of a result: a box, or the digits of an object. -/
def rdP (m : MemoryState) (r : Array RuntimeValue) : Except String Nat :=
  match r.toList with
  | [.addr (.val p)] =>
    let a := p.address.toNat
    .ok (if a % 2 == 1 then a / 2 else limbsVal m (PureVeirTest.RcLive.rd m (a + 24) 8) (PureVeirTest.RcLive.rd m (a + 16) 8))
  | _ => .error "the result is no address"

def modC (ds : List (Decl .impure)) (root : Name) (lp on d : Bool) : Except String MModule := do
  let C ← match emitR eN root ds .br with | .ok C => pure C | .error e => throw s!"emitter: {e}"
  let ap ← match applyFnRC (progC ds) with | .ok ap => pure ap | .error e => throw s!"pg_apply_1: {e}"
  return (linkL lp false on (dirMod d ap inlineDec C)).module

def rowP (ds : List (Decl .impure)) (root : Name) (lp on d : Bool) : Except String Row := do
  cmp (← modC ds root lp on d) (mangle (nameStr root)) (fun ctx op => withSha (envP ctx op)) startU rdP

def retV (n : Nat) : Code .impure := .return (v n)

/-- `unit`: a constructor without fields. (Written here; it is not the input of `RcMain/Census`.) -/
def unitP : List (Decl .impure) :=
  [decl rootC [] (.let (lt 1 (.ctor { name := ``PUnit.unit, cidx := 0, size := 0, usize := 0, ssize := 0 } #[])) (retV 1))]

/-- `2^40 * 2^40`: not in the short way of the product. -/
def mulP : List (Decl .impure) :=
  [decl rootC [] (.let (lt 1 (nat (2 ^ 40))) <| .let (lt 2 (nat (2 ^ 40))) <| .let (lt 3 (app2 ``Nat.mul 1 2)) (retV 3))]

/-- One block step of SHA-256 on the state `[5, 0, …]` and the block `[7, 0, …]`, two arrays of words. -/
def shaP : List (Decl .impure) :=
  [decl rootC [] (.let (lt 1 (nat 1)) <| .let (lt 2 (nat 512)) <| .let (lt 3 (app2 ``Nat.shiftLeft 1 2)) <|
    .let (lt 4 (nat 5)) <| .let (lt 5 (app2 ``Nat.add 3 4)) <|
    .let (lt 11 (nat 1)) <| .let (lt 12 (nat 1024)) <| .let (lt 13 (app2 ``Nat.shiftLeft 11 12)) <|
    .let (lt 14 (nat 7)) <| .let (lt 15 (app2 ``Nat.add 13 14)) <|
    .let (lt 21 (app2 `Prim.sha256Absorb 5 15)) (retV 21))]

#guard good (rowP unitP rootC true true false) 0 ((70, 1), (13, 0), (162678, 356))
#guard good (rowP mulP rootC true true false) (2 ^ 80) ((71, 40), (13, 6), (167464, 93061))
#guard good (rowP shaP rootC true true false) (PureVeir.shaCall.natF [2 ^ 512 + 5, 2 ^ 1024 + 7])
  ((73, 17), (13, 6), (181192, 49451))
-- `fib 10`, called through a closure; then with calls on registers
#guard good (rowP fibCloDs mainCN true true false) 55 ((75, 21), (13, 6), (191454, 67336))
#guard good (rowP fibCloDs mainCN true true true) 55 ((75, 21), (13, 6), (215703, 91585))

end PureVeirTest.Used
