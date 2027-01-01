import PureVeirTest.RcLive.ModelRun
import PureVeir.Compiler.RCReuse

/-!
# The invariant for programs that write a cell again

Two programs, compiled by `compileProgRCBR` (kinds `br`, `brn`, `brd`), run in the memory model with
a check of the memory at **every** call:

* `revP`: `sum (rev (mk 4) nil)`; `rev` reuses the cells of its unique argument, and the reused cell
  points to a younger cell, so `ord` fails;
* `shP`: a list that is used again after the call that takes it (the reset finds a count above one),
  and `ev`, whose path for a list of odd length has a token and no constructor (the token is freed).

The checks: `ord` (fields are older: a clause of `CLive`), `acy` (the live cells have a rank: the
cells without a live child are removed again and again until none is left), `pos` (counts are not
zero), `tok` (the first argument of a reuse without its own check is a box, or a live cell with
count one, no fields, that no field of a live cell and no other argument refers to).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open Veir Veir.Data

namespace PureVeirTest.RcReuse.ModelRun

open PureVeirTest.RcMain PureVeirTest.RcLive
open PureVeirTest.SimNonVacuity (Tm)

def mkN : Name := `PureVeirTest.RcReuse.mk
def revN : Name := `PureVeirTest.RcReuse.rev
def sumN : Name := `PureVeirTest.RcReuse.sum
def evN : Name := `PureVeirTest.RcReuse.ev
def mainRN : Name := `PureVeirTest.RcReuse.mainR
def mainSN : Name := `PureVeirTest.RcReuse.mainS

def cNil : CtorInfo := { name := `L.nil, cidx := 0, size := 0, usize := 0, ssize := 0 }
def cCons : CtorInfo := { name := `L.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }

/-- `mk n := if n = 0 then nil else cons n (mk (n - 1))`. -/
def mkD : Decl .impure := decl mkN [72] <| onZero 74 72
  (.let (lt 82 (nat 1)) <| .let (lt 83 (app2 ``Nat.sub 72 82)) <|
   .let (lt 84 (.fap mkN #[.fvar (v 83)])) <|
   .let (lt 86 (.ctor cCons #[.fvar (v 72), .fvar (v 84)])) <| go 80 86)
  (.let (lt 87 (.ctor cNil #[])) <| go 80 87)

/-- `rev l a := match l with | nil => a | cons h t => rev t (cons h a)`. -/
def revD : Decl .impure := decl revN [10, 11] <|
  .cases (.mk `L tobj (v 10) #[
    .ctorAlt cNil (.return (v 11)) rfl,
    .ctorAlt cCons (.let (lt 12 (.oproj 0 (v 10))) <| .let (lt 13 (.oproj 1 (v 10))) <|
      .let (lt 14 (.ctor cCons #[.fvar (v 12), .fvar (v 11)])) <|
      .let (lt 15 (.fap revN #[.fvar (v 13), .fvar (v 14)])) <| .return (v 15)) rfl])

def sumD : Decl .impure := decl sumN [20] <|
  .cases (.mk `L tobj (v 20) #[
    .ctorAlt cNil (.let (lt 21 (nat 0)) <| .return (v 21)) rfl,
    .ctorAlt cCons (.let (lt 22 (.oproj 0 (v 20))) <| .let (lt 23 (.oproj 1 (v 20))) <|
      .let (lt 24 (.fap sumN #[.fvar (v 23)])) <| .let (lt 25 (app2 ``Nat.add 22 24)) <|
      .return (v 25)) rfl])

/-- `ev l := match l with | nil => nil | cons h t => match t with | nil => nil
    | cons h' t' => cons 5 (cons h' (ev t'))`. -/
def evD : Decl .impure := decl evN [30] <|
  .cases (.mk `L tobj (v 30) #[
    .ctorAlt cNil (.let (lt 31 (.ctor cNil #[])) <| .return (v 31)) rfl,
    .ctorAlt cCons (.let (lt 33 (.oproj 1 (v 30))) <| .let (lt 34 (nat 5)) <|
      .cases (.mk `L tobj (v 33) #[
        .ctorAlt cNil (.let (lt 35 (.ctor cNil #[])) <| .return (v 35)) rfl,
        .ctorAlt cCons (.let (lt 36 (.oproj 0 (v 33))) <| .let (lt 37 (.oproj 1 (v 33))) <|
          .let (lt 38 (.fap evN #[.fvar (v 37)])) <|
          .let (lt 39 (.ctor cCons #[.fvar (v 36), .fvar (v 38)])) <|
          .let (lt 40 (.ctor cCons #[.fvar (v 34), .fvar (v 39)])) <| .return (v 40)) rfl])) rfl])

/-- `sum (rev (mk 4) nil)`: 10. -/
def mainRD : Decl .impure := decl mainRN [] <|
  .let (lt 1 (nat 4)) <| .let (lt 2 (.fap mkN #[.fvar (v 1)])) <| .let (lt 3 (.ctor cNil #[])) <|
  .let (lt 4 (.fap revN #[.fvar (v 2), .fvar (v 3)])) <| .let (lt 5 (.fap sumN #[.fvar (v 4)])) <|
  .return (v 5)

/-- `let l := mk 5; let a := rev l nil; let b := ev l; sum a + sum (ev b)`: 15 + (5 + 4 + 5 + 2). -/
def mainSD : Decl .impure := decl mainSN [] <|
  .let (lt 1 (nat 5)) <| .let (lt 2 (.fap mkN #[.fvar (v 1)])) <| .let (lt 3 (.ctor cNil #[])) <|
  .let (lt 4 (.fap revN #[.fvar (v 2), .fvar (v 3)])) <| .let (lt 5 (.fap evN #[.fvar (v 2)])) <|
  .let (lt 6 (.fap evN #[.fvar (v 5)])) <| .let (lt 7 (.fap sumN #[.fvar (v 4)])) <|
  .let (lt 8 (.fap sumN #[.fvar (v 6)])) <| .let (lt 9 (app2 ``Nat.add 7 8)) <| .return (v 9)

def revP : List (Decl .impure) := [mkD, revD, sumD, mainRD]
def shP : List (Decl .impure) := [mkD, revD, sumD, evD, mainSD]

abbrev Cell := Nat × Nat × Nat × List Nat

/-- Remove the cells without a live child, `k` times. -/
def peel : Nat → List Cell → List Cell
  | 0, L => L
  | k + 1, L => peel k (L.filter fun e => e.2.2.2.any fun p => L.any fun e' => e'.2.1 == p)

def acyB (b : Nat) (m : MemoryState) : Bool := let L := liveL b m; (peel L.length L).isEmpty

def addrs (a : Array RuntimeValue) : List Nat := a.toList.filterMap fun
  | .addr (.val p) => some p.address.toNat
  | _ => none

/-- The token clause at the call of the unchecked reuse `_rcb_reuse.t.n`. -/
def tokB (b : Nat) (reuses : List ByteArray) (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState) : Bool :=
  !reuses.contains s || match addrs a with
    | w :: ys => w % 2 == 1 ||
      (let L := liveL b m
       L.any (fun e => e.2.1 == w && e.2.2.1 == 1 && e.2.2.2.isEmpty) &&
         !(ys ++ L.flatMap (·.2.2.2)).contains w)
    | [] => false

/-- One level of the oracle with a check at every call. -/
def stepA (mon : ByteArray → Array RuntimeValue → MemoryState → Bool) (fns : List (ByteArray × MFunc))
    (c : CallOracle) : CallOracle :=
  fun s a m => if !mon s a m then .fail none
    else if s = sym "pg_free" then pgFreeModel a m
    else if s = sym "pg_alloc" then pgAlloc a m
    else match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG Tm c 4000 q.2 a m
      | none => .fail none

def runA (mon : ByteArray → Array RuntimeValue → MemoryState → Bool) (fns : List (ByteArray × MFunc)) :
    Nat → CallOracle
  | 0 => fun _ _ _ => .fail none
  | n + 1 => fun s a m => stepA mon fns (runA mon fns n) s a m

inductive Mode | br | brn | brd

def emit (ds : List (Decl .impure)) (f : Name) : Mode → Except CompileError Compiled
  | .br => compileProgRCBR (progC ds) [f] true false false
  | .brn => compileProgRCBR (progC ds) [f] true false false (mask := false)
  | .brd => compileProgRCBR (progC ds) [f] true false false (rrd := true)

def showRun (ds : List (Decl .impure)) (f : Name) (md : Mode) : String :=
  match emit ds f md with
  | .error _ => "not emitted"
  | .ok C =>
    let t := (C.module.funcs.filter (!·.blocks.isEmpty)).map (fun g => (sym g.name, g)) ++
      (tableC ds [] fibBs).drop ds.length
    let ((sh : List (Nat × Option Nat))) := (RCB.rrProg (progC ds) [f] false (md matches .brd)).2
    let reuses := if md matches .brd then [] else sh.filterMap fun
      | (n, some k) => some (sym (mangle (nameStr (RCB.reuseName k n)))) | _ => none
    let m₀ := t.foldl (fun m q => m.addSymbol q.1 1) MemoryState.empty
    let b := m₀.objects.size
    let go (mon : ByteArray → Array RuntimeValue → MemoryState → Bool) : String :=
      match runA mon t 200 (sym (mangle (nameStr f))) #[] m₀ with
      | .ok (m, #[.addr (.val p)]) =>
        s!"box {p.address.toNat / 2 * (p.address.toNat % 2)}, cells {m.objects.size - b}, live {(liveL b m).length}"
      | .ok _ => "other result" | .ub _ => "ub" | .fail _ => "STOPS"
    -- two events: the run stops at the first one, so `STOPS` says that it happens
    let boxTok := fun s a (_ : MemoryState) => !(reuses.contains s && (addrs a).head?.any (· % 2 == 1))
    let decTok := fun s a m => !(s == sym "pg_dec" && (liveL b m).any fun e =>
      (addrs a).head? == some e.2.1 && e.2.2.1 == 1 && e.2.2.2.isEmpty)
    s!"a reuse with a box: {go boxTok} | an unused token is freed: {go decTok} | no check: {go fun _ _ _ => true} | ord: {go fun _ _ m => ordB b m} | acy: {go fun _ _ m => acyB b m} | pos: {go fun _ _ m => posB b m} | tok: {go (tokB b reuses)}"

#eval showRun revP mainRN .br
#eval showRun revP mainRN .brn
#eval showRun revP mainRN .brd
#eval showRun shP mainSN .br
#eval showRun shP mainSN .brn
#eval showRun shP mainSN .brd

end PureVeirTest.RcReuse.ModelRun
