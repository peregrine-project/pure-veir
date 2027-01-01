import PureVeirTest.RcNumAlloc.Run
import PureVeir.Proof.RcNumAlloc.FrontS

/-!
# Evaluations of the program theorem for the reuse emitter with two allocators

`okR` evaluates the premises of `rcFrontS_num_start` but the handlers and the kernels, the source run, and VeIR's run
of the parsed module. These are evaluations, not proofs.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Arena PureVeir.Proof.ArenaHm PureVeir.Proof.NumAlloc
open PureVeir.Proof.Mpn (kernelNames)
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain

namespace PureVeirTest.RcNumAlloc

/-- The module of the reuse emitter linked with `ownFns`. -/
def compR (ds : List (Decl .impure)) (K : Kd) (alc on : Bool) : Except String Compiled :=
  match emitR eN mainN ds K with
  | .ok C => let C' := arMod alc on C; .ok { C' with module := linkOwn C'.module }
  | .error e => .error s!"emitter: {e}"

/-- The premises of `rcFrontS_num_start`, by name. -/
def premR (ds : List (Decl .impure)) (K : Kd) (alc on : Bool) : Except String (List (String × Bool)) := do
  let C ← match emitR eN mainN ds K with | .ok C => pure C | .error e => throw s!"emitter: {e}"
  let (ctx, mop) ← parseModule (← compR ds K alc on).module.print
  let M := envOwn ctx mop
  let X := cntOf eN mainN ds K
  return [("gate", rcCheckR 1000 eN mainN ds X), ("out", rcOutRA alc on mainN X),
    ("parsed", rcParsedRA M Tm alc on mainN X (arMod alc on C)), ("ar", rcArR mainN X),
    ("runtime", ownShapesB M Tm), ("budget", budgetB 100000 eN mainN ds),
    ("hev", (evalM 304 (tableGR mainN X) 100 (mangle (nameStr mainN)) [] (startK arNext)).isSome),
    ("exts", ("pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: kernelNames).all fun n =>
      (M.functions[PureVeir.Compiler.sym n]?).isNone),
    ("start", decide ((MemoryState.ofModule M heapLimit).nextBase ≤ 2 ^ 20))]

/-- All premises hold, the source returns `k`, and VeIR's run returns `k` and leaves nothing in both allocators. -/
def okR (ds : List (Decl .impure)) (K : Kd) (alc on : Bool) (k : Nat) : Bool :=
  (match premR ds K alc on with | .ok l => l.all (·.2) | .error _ => false) &&
  (match callDecl (progFull ds) 100000 mainN [] with | .ok (.num j) => j == k | _ => false) &&
  match (do runMod (← compR ds K alc on) mainN) with
    | .ok r => r.num == k && r.used == r.onLists && r.live == 0 && r.behind
    | .error _ => false

#guard okR (mulDs (2 ^ 31) 3) .br true true (2 ^ 31 * 3)
#guard [Kd.br, .brn, .brd].all fun K => okR (loopDs 5 (2 ^ 31) 7) K true true 385523
#guard okR (loopDs 5 (2 ^ 31) 7) .br false false 385523
-- controls: another number; a product above `2^63`, where `hev` is false
#guard !okR (loopDs 5 (2 ^ 31) 7) .br true true 385524
#guard match premR (loopDs 5 (2 ^ 60) 7) .br true true with
  | .ok l => (l.filter (!·.2)).map (·.1) == ["hev"]
  | .error _ => false

end PureVeirTest.RcNumAlloc
