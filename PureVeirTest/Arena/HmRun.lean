import PureVeirTest.RcRlink.Checks
import PureVeir.Proof.Arena.FrontE

/-!
# The premise `hm` on the dumps

A script: `lean --tstack=4000000 --run PureVeirTest/Arena/HmMain.lean SECONDS CAP fast|slow NAMES`. For the dumps with
these names (without names: the 30 dumps) and the five tables (borrowed parameters with `projB` true and false; reuse
`br`, `brn`, `brd`): the evaluation `runM` of the model from `modelMem (2^62) m`, where `m` is the start memory
of the parsed module with the objects of an arena. By `hm_of_run` a returning evaluation is the premise `hm`.
It prints the number, the λpure value, the heap objects allocated and those alive at the end.
`CAP > 0` replaces every number literal above `CAP` by `CAP`; `CAP = 0` keeps the literals. The script ends at
the limit and lists the settings that did not finish; nothing is known about those.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Arena
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain

namespace PureVeirTest.Arena.HmRun


inductive Tb where
  | bor (projB : Bool)
  | reu (K : Kd) (s : String)

def Tb.str : Tb → String
  | .bor b => s!"bor{if b then "+" else "-"}"
  | .reu _ s => s

def tbs : List Tb := [.bor true, .bor false, .reu .br "br", .reu .brn "brn", .reu .brd "brd"]

/-- The compiled module and the table of the knot `knotRC` in `hm`. -/
def comp (ds : List (Decl .impure)) : Tb → Except String (Compiled × List (ByteArray × MFunc))
  | .bor b => match emitRCB0 Dump.eR Dump.mainR ds b with
    | .ok C => .ok (C, tableGB Dump.eR Dump.mainR ds b)
    | .error e => throw s!"emitter: {e}"
  | .reu K _ => match emitR Dump.eR Dump.mainR ds K with
    | .ok C => .ok (C, tableGR Dump.mainR (cntOf Dump.eR Dump.mainR ds K))
    | .error e => throw s!"emitter: {e}"

def srcVal (ds : List (Decl .impure)) : String :=
  match callDecl (progFull ds) 100000000 Dump.mainR [] with
  | .ok (.num k) => toString k
  | .ok _ => "no number"
  | .timeout => "timeout"
  | _ => "stuck"

def runHm (ds : List (Decl .impure)) (tb : Tb) : Except String (Nat × Nat × Nat) := do
  let (C, t) ← comp ds tb
  let (ctx, mop) ← parseModule C.module.print
  let M := moduleEnvRC ctx mop
  let m₀ := modelMem (2 ^ 62) (withArena (2 ^ 40) (MemoryState.ofModule M heapLimit))
  match runM Tm (100000000 + 4) t 100000000 (sym (mangle (nameStr Dump.mainR))) #[] m₀ with
  | .ok (m, #[.addr (.val p)]) =>
    let new := (m.objects.toList.drop m₀.objects.size).filter (·.frame.isNone)
    if p.address.toNat % 2 == 1 then
      return (p.address.toNat / 2, new.length, (new.filter (·.live)).length)
    else throw "the result is no box"
  | .ok _ => throw "the result is no address"
  | .ub _ => throw "undefined behaviour"
  | .fail _ => throw "the run fails"

/-- The same by `evalM` (`hm_of_eval`): the number, the bytes allocated, the objects alive at the end. The next
    address is that of the start memory of `runHm`. -/
def runFast (ds : List (Decl .impure)) (tb : Tb) : Except String (Nat × Nat × Nat) := do
  let (_, t) ← comp ds tb
  let b := (allocState + stLen + 1 + 15) / 16 * 16
  match ArenaHm.evalM (100000000 + 4) t 100000000 (mangle (nameStr Dump.mainR)) [] (ArenaHm.startK b) with
  | some (.p p, k) =>
    if p % 2 == 1 then return (p / 2, k.next - b, k.live.length) else throw "the result is no box"
  | some _ => throw "the result is no address"
  | none => throw "the evaluator stops"


def main (args : List String) : IO Unit := do
  let arg := fun i d => ((args[i]?).bind (·.toNat?)).getD d
  let fast := args[2]? != some "slow"
  let ps := if args.length > 3 then args.drop 3 else Census.suite
  let left ← IO.mkRef (ps.flatMap fun p => (tbs.map (·.str) ++ ["source"]).map fun s => (p, s))
  let t0 ← IO.monoMsNow
  -- one thread for each program: a long one does not hold up the others
  let ts ← ps.mapM fun p => IO.asTask (prio := .dedicated) do
    let ds := (← PureVeirTest.RcBlink.dump p).map (PureVeirTest.RcRlink.capD (arg 1 0))
    for tb in tbs do
      let r := match if fast then runFast ds tb else runHm ds tb with
        | .ok (k, a, l) => s!"value {k}, allocated {a}, alive {l}"
        | .error e => s!"NO RESULT: {e.take 200}"
      IO.println s!"{p} {tb.str}: {r} ({(← IO.monoMsNow) - t0} ms)"
      (← IO.getStdout).flush
      left.modify fun js => js.filter (· != (p, tb.str))
    -- last, since this evaluator is recursive in the length of the run and may end the process
    let s := srcVal ds
    IO.println s!"{p} source {s} ({(← IO.monoMsNow) - t0} ms)"
    (← IO.getStdout).flush
    left.modify fun js => js.filter (· != (p, "source"))
  repeat
    if (← IO.monoMsNow) - t0 > arg 0 45 * 1000 then break
    if ← ts.allM fun t => return (← IO.getTaskState t) matches .finished then break
    IO.sleep 200
  IO.println s!"not finished: {(← left.get).map fun j => s!"{j.1} {j.2}"}"
  (← IO.getStdout).flush
  IO.Process.exit 0

end PureVeirTest.Arena.HmRun
