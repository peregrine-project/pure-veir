import PureVeirTest.RCHarness
import PureVeirTest.SimNonVacuity
import PureVeirTest.RcMain.BinTrees
import PureVeir.Proof.RcBlink.FrontB

/-!
# The hypotheses of `rcFrontB_interp`, evaluated

`checkB ds root projB`: evaluates the gate `rcCheckBB`, runs the emitter `emitRCB0`, prints its
module, parses the text with VeIR's parser, and evaluates every hypothesis of `rcFrontB_start` that
is a computation on the emitter's output or on the parsed module. `runB` is VeIR's run of the parsed
module: the number it returns, the heap objects it allocated and those alive at the end.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcBlink PureVeir.Proof.RcFront
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain

namespace PureVeirTest.RcBlink

structure CheckR where
  gate : Bool
  out : Bool
  parsed : Bool
  /-- `pg_alloc` and `pg_free` have no body in the parsed module. -/
  exts : Bool
  start : Bool
  deriving DecidableEq, Repr

def CheckR.ok (r : CheckR) : Bool := decide (r = ⟨true, true, true, true, true⟩)

def checkB (e : FVarId) (ds : List (Decl .impure)) (root : Name) (projB : Bool) :
    Except String CheckR := do
  let C ← match emitRCB0 e root ds projB with
    | .ok C => pure C | .error e => throw s!"emitter: {e}"
  let (ctx, mop) ← parseModule C.module.print
  let M := moduleEnvRC ctx mop
  return { gate := rcCheckBB e root ds projB, out := rcOutBB e root ds projB,
           parsed := rcParsedBB M Tm e root ds projB C,
           exts := (M.functions[sym "pg_alloc"]?).isNone && (M.functions[sym "pg_free"]?).isNone,
           start := decide ((MemoryState.ofModule M heapLimit).nextBase < 2 ^ 64) }

def okB (e : FVarId) (ds : List (Decl .impure)) (root : Name) (projB : Bool) : Bool :=
  match checkB e ds root projB with
  | .ok r => r.ok
  | .error _ => false

/-- VeIR's run: the number of the result, the heap objects allocated, those alive at the end. -/
def runB (e : FVarId) (ds : List (Decl .impure)) (root : Name) (projB : Bool) :
    Except String (Nat × Nat × Nat) := do
  let C ← match emitRCB0 e root ds projB with
    | .ok C => pure C | .error e => throw s!"emitter: {e}"
  let (ctx, mop) ← parseModule C.module.print
  let M := moduleEnvRC ctx mop
  let m₀ := MemoryState.ofModule M heapLimit
  match interpretSym M (sym (mangle (nameStr root))) #[] m₀ with
  | .ok (m, #[.addr (.val p)]) =>
    let new := (m.objects.toList.drop m₀.objects.size).filter (·.frame.isNone)
    if p.address.toNat % 2 == 1 then
      return (p.address.toNat / 2, new.length, (new.filter (·.live)).length)
    else throw "the result is no box"
  | .ok _ => throw "the result is no address"
  | .ub _ => throw "undefined behaviour"
  | .fail _ => throw "the run fails"

/-- The dump `p` of the suite. -/
def dump (p : String) : IO (List (Decl .impure)) := do
  let s ← Census.readDump p
  match Census.decls (Census.lines s) with
  | .error e => throw (.userError s!"{p}: parse error: {e}")
  | .ok ds => return ds

/-- The checks of the dumps, both values of `projB`. Fails when one does not hold. -/
def suiteB (ps : List String) : IO Unit := do
  let mut bad := 0
  for p in ps do
    let ds ← dump p
    for projB in [true, false] do
      match checkB Dump.eR ds Dump.mainR projB with
      | .error e => bad := bad + 1; IO.println s!"{p} projB {projB}: {e.take 200}"
      | .ok r =>
        unless r.ok do bad := bad + 1
        IO.println s!"{p} projB {projB}: {if r.ok then "all checks hold" else reprStr r}"
  unless bad == 0 do throw (.userError s!"{bad} settings fail")
  IO.println s!"{ps.length} programs, all checks hold"

end PureVeirTest.RcBlink
