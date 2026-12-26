import PureVeirTest.RCHarness
import PureVeirTest.SimNonVacuity
import PureVeir.Proof.RcLink.MainLink

/-!
# The hypotheses of the link, evaluated on a parsed module

`linkCheck ds root Cs Bs`: emits the program with `compileProgRC`, prints it, parses the text with
VeIR's parser, and evaluates on the module environment `moduleEnvRC` every hypothesis of
`rcMain_module` that is a computation on the emitter's output or on the parsed module, and VeIR's
run.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcLink Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity

namespace PureVeirTest.RcLink

/-- The results of the checks, in the order of `rcMain_module`. -/
structure LinkR where
  frag : Bool
  comp : Bool
  typed : Bool
  module : Bool
  shapes : Bool
  /-- `pg_alloc` and `pg_free` have no body in the parsed module. -/
  exts : Bool
  start : Bool
  deriving DecidableEq, Repr

def LinkR.ok (r : LinkR) : Bool := decide (r = ⟨true, true, true, true, true, true, true⟩)

def linkCheck (ds : List (Decl .impure)) (root : Name) (Cs Bs : List Name) : Except String LinkR := do
  let C ← match compileProgRC (progC ds) [root] with
    | .ok C => pure C | .error e => throw (toString e)
  let (ctx, mop) ← parseModule C.module.print
  let M := moduleEnvRC ctx mop
  return { frag := rcFragB ds Cs Bs, comp := compB ds, typed := rcTypB ds Cs Bs,
           module := rcModB ds Cs Bs C, shapes := modShapesB M Tm ds Cs Bs C,
           exts := (M.functions[sym "pg_alloc"]?).isNone && (M.functions[sym "pg_free"]?).isNone,
           start := decide ((MemoryState.ofModule M heapLimit).nextBase < 2 ^ 64) }

def linkOk (ds : List (Decl .impure)) (root : Name) (Cs Bs : List Name) : Bool :=
  match linkCheck ds root Cs Bs with
  | .ok r => r.ok
  | .error _ => false

/-- VeIR's run of the parsed module: the number whose box it returns. -/
def veirNum (ds : List (Decl .impure)) (root : Name) : Option Nat :=
  match compileProgRC (progC ds) [root] with
  | .error _ => none
  | .ok C => match parseModule C.module.print with
    | .error _ => none
    | .ok (ctx, mop) =>
      let M := moduleEnvRC ctx mop
      match interpretSym M (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M heapLimit) with
      | .ok (_, #[.addr (.val p)]) =>
        if p.address.toNat % 2 == 1 then some (p.address.toNat / 2) else none
      | _ => none

end PureVeirTest.RcLink
