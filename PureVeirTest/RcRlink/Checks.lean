import PureVeirTest.RcBlink.Checks
import PureVeir.Proof.RcRlink.FrontS

/-!
# The hypotheses of the theorem of the emitter with reset and reuse, evaluated

`checkR e ds root K`: evaluates the gate `rcCheckR` with the counted program of the passes, runs the
emitter `emitR`, prints its module, parses the text with VeIR's parser, and evaluates every hypothesis of
`rcFrontS_start` that is a computation on the output or on the parsed module. VeIR's runs of the parsed
modules are in `GateRun.lean`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain
open PureVeirTest.RcBlink (dump)

namespace PureVeirTest.RcRlink

structure CheckR where
  gate : Bool
  out : Bool
  parsed : Bool
  /-- `pg_alloc` and `pg_free` have no body in the parsed module. -/
  exts : Bool
  start : Bool
  deriving DecidableEq, Repr

def CheckR.ok (r : CheckR) : Bool := decide (r = ⟨true, true, true, true, true⟩)

def checkR (e : FVarId) (ds : List (Decl .impure)) (root : Name) (K : Kd) : Except String CheckR := do
  let C ← match emitR e root ds K with
    | .ok C => pure C | .error e => throw s!"emitter: {e}"
  let X := cntOf e root ds K
  let (ctx, mop) ← parseModule C.module.print
  let M := moduleEnvRC ctx mop
  return { gate := rcCheckR 1000 e root ds X, out := rcOutR root X, parsed := rcParsedR M Tm root X C,
           exts := (M.functions[sym "pg_alloc"]?).isNone && (M.functions[sym "pg_free"]?).isNone,
           start := decide ((MemoryState.ofModule M heapLimit).nextBase < 2 ^ 64) }

def okR (e : FVarId) (ds : List (Decl .impure)) (root : Name) (K : Kd) : Bool :=
  match checkR e ds root K with
  | .ok r => r.ok
  | .error _ => false

def kinds : List (String × Kd) := [("br", .br), ("brn", .brn), ("brd", .brd)]

/-- The number literals above `c` replaced by `c`. -/
partial def capC (c : Nat) : Code .impure → Code .impure
  | .let d k =>
    let v := match d.value with
      | .lit (.nat n) => .lit (.nat (min n c))
      | v => v
    .let { d with value := v } (capC c k)
  | .jp d k => .jp (RC.funWith d (capC c d.value)) (capC c k)
  | .cases cs => .cases (cs.updateAlts (cs.alts.map fun a => RC.altWith a (capC c a.getCode)))
  | k => k

/-- `c = 0`: no cap. -/
def capD (c : Nat) (d : Decl .impure) : Decl .impure :=
  match d.value with
  | .code b => if c == 0 then d else { d with value := .code (capC c b) }
  | .extern _ => d

/-- VeIR's run: the number of the result, the heap objects allocated, those alive at the end. -/
def runR (e : FVarId) (ds : List (Decl .impure)) (root : Name) (K : Kd) :
    Except String (Nat × Nat × Nat) := do
  let C ← match emitR e root ds K with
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

/-- The checks of the dumps in the three kinds. Fails when one does not hold. -/
def suiteR (ps : List String) : IO Unit := do
  let mut bad := 0
  for p in ps do
    let ds ← dump p
    for (s, K) in kinds do
      match checkR Dump.eR ds Dump.mainR K with
      | .error e => bad := bad + 1; IO.println s!"{p} {s}: {e.take 200}"
      | .ok r =>
        unless r.ok do bad := bad + 1
        IO.println s!"{p} {s}: {if r.ok then "all checks hold" else reprStr r}"
  unless bad == 0 do throw (.userError s!"{bad} settings fail")
  IO.println s!"{ps.length} programs, all checks hold"

end PureVeirTest.RcRlink
