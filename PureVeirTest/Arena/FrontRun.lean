import PureVeirTest.Arena.Lockstep
import PureVeirTest.Arena.HmRun
import PureVeir.Proof.Arena.FrontE

/-!
# The computed premises of `rcFrontB_arena` and `rcFrontS_arena` on the dumps

A script: `lean --tstack=4000000 --run PureVeirTest/Arena/FrontRun.lean SECONDS CAP check|run NAMES`.

* `check`: for the five emitters of `HmRun.lean` and the four values of the flags `alc` (inline path of
  `pg_alloc`) and `on` (`natTag`): the module `arMod alc on C` is printed and parsed, and the premises
  `rcCheckBB`/`rcCheckR`, `rcOutBA`/`rcOutRA`, `rcParsedBA`/`rcParsedRA`, `rcArBB`/`rcArR`, the missing bodies of
  `pg_alloc` and `pg_free` (`arHandlers_of_externals`) and `nextBase ≤ 2^20` are evaluated.
* `run`: VeIR's run of the parsed module over the arena, from the start memory of `arStart_module`, for
  the flags both on and both off. The number is compared with λpure, and the blocks on the free lists with the used region.

`NAMES` are dumps (none: all) and emitters (`bor+`, `bor-`, `br`, `brn`, `brd`; none: all).
`CAP > 0` replaces the number literals above `CAP` by `CAP`. The settings that did not finish are listed.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Arena
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain
open PureVeirTest.Arena.HmRun
open PureVeirTest.RcLive (rd)

namespace PureVeirTest.Arena.FrontRun

def extAr (s : ByteArray) : Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) :=
  if s == sym "pg_alloc" then some (raAlloc Tm slowFail)
  else if s == sym "pg_free" then some (raFree Tm)
  else externalsRC s

def envAr (ctx : WfIRContext OpCode) (mop : OperationPtr) : ModuleEnv ctx :=
  { moduleEnv ctx mop with externals := extAr }

/-- The premises, by name. -/
def premises (ds : List (Decl .impure)) (tb : Tb) (alc on : Bool) : Except String (List (String × Bool)) := do
  let e := Dump.eR
  let root := Dump.mainR
  let (C, _) ← comp ds tb
  let C' := arMod alc on C
  let (ctx, mop) ← parseModule C'.module.print
  let M := envAr ctx mop
  let mem := [("exts", (M.functions[sym "pg_alloc"]?).isNone && (M.functions[sym "pg_free"]?).isNone),
    ("start", decide ((MemoryState.ofModule M heapLimit).nextBase ≤ 2 ^ 20))]
  match tb with
  | .bor b => return [("gate", rcCheckBB e root ds b), ("out", rcOutBA alc on e root ds b),
      ("parsed", rcParsedBA M Tm alc on e root ds b C'), ("ar", rcArBB e root ds b)] ++ mem
  | .reu K _ =>
    let X := cntOf e root ds K
    return [("gate", rcCheckR 1000 e root ds X), ("out", rcOutRA alc on root X),
      ("parsed", rcParsedRA M Tm alc on root X C'), ("ar", rcArR root X)] ++ mem

/-- The start memory with an arena of 16 MB, with the allocator's state written. The limit is `2^62`: a stack
    object (`alloca`, at a call of a closure) lies behind the allocator's state at `2^45`, so with a lower limit
    every run that needs one fails. -/
def startM {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) : MemoryState :=
  let n := 2 ^ 24
  let m := withArena n (MemoryState.ofModule M (2 ^ 62))
  let m := (List.range allocClasses).foldl (fun m k => poke m (freeSlot k) 0) m
  poke (poke m allocState (2 ^ 20)) (allocState + 8) (2 ^ 20 + n)

/-- VeIR's run over the arena: the number, the used bytes, the bytes on the free lists, their blocks, whether the
    blocks are distinct. -/
def runAr (ds : List (Decl .impure)) (tb : Tb) (alc on : Bool) : Except String (Nat × Nat × Nat × Nat × Bool) := do
  let (C, _) ← comp ds tb
  let (ctx, mop) ← parseModule (arMod alc on C).module.print
  let M := envAr ctx mop
  match interpretSym M (sym (mangle (nameStr Dump.mainR))) #[] (startM M) with
  | .ok (m, #[.addr (.val p)]) =>
    let fb := freeBlocks m
    if p.address.toNat % 2 == 1 then
      return (p.address.toNat / 2, rd m allocState 8 - 2 ^ 20, (fb.map (·.2)).sum, fb.length,
        (fb.map (·.1)).eraseDups.length == fb.length)
    else throw "the result is no box"
  | .ok _ => throw "the result is no address"
  | .ub _ => throw "undefined behaviour"
  | .fail _ => throw "the run fails"

def flags : List (Bool × Bool) := [(true, true), (true, false), (false, true), (false, false)]

def main (args : List String) : IO Unit := do
  let arg := fun i d => ((args[i]?).bind (·.toNat?)).getD d
  let chk := args[2]? != some "run"
  let names := args.drop 3
  let sel := tbs.filter fun tb => names.contains tb.str
  let tbs := if sel.isEmpty then tbs else sel
  let ps := names.filter fun p => sel.all fun tb => tb.str != p
  let ps := if ps.isEmpty then Census.suite else ps
  let fl := if chk then flags else [(true, true), (false, false)]
  let jobs := ps.flatMap fun p => tbs.flatMap fun tb => fl.map fun f => (p, tb.str, f)
  let left ← IO.mkRef jobs
  let good ← IO.mkRef 0
  let t0 ← IO.monoMsNow
  let ts ← ps.mapM fun p => IO.asTask (prio := .dedicated) do
    let ds := (← PureVeirTest.RcBlink.dump p).map (PureVeirTest.RcRlink.capD (arg 1 0))
    let s := if chk then "" else srcVal ds
    for tb in tbs do
      for (alc, on) in fl do
        let (ok, msg) := if chk then match premises ds tb alc on with
            | .ok l => (l.all (·.2), s!"{(l.filter (!·.2)).map (·.1)}")
            | .error e => (false, e)
          else match runAr ds tb alc on with
            | .ok (k, u, b, n, d) => (toString k == s && u == b && d,
                s!"value {k} (source {s}), used {u}, on free lists {b} in {n} blocks")
            | .error e => (false, e)
        if ok then good.modify (· + 1)
        if !ok || !chk then
          IO.println s!"{if ok then "OK " else "BAD"} {p} {tb.str} alc {alc} on {on}: {msg.take 300}"
          (← IO.getStdout).flush
        left.modify fun js => js.filter (· != (p, tb.str, (alc, on)))
  repeat
    if (← IO.monoMsNow) - t0 > arg 0 45 * 1000 then break
    if ← ts.allM fun t => return (← IO.getTaskState t) matches .finished then break
    IO.sleep 200
  IO.println s!"{← good.get} of {jobs.length} settings hold, {(← IO.monoMsNow) - t0} ms"
  let l ← left.get
  IO.println s!"not finished: {l.length} {(l.map (·.1)).eraseDups}"
  (← IO.getStdout).flush
  IO.Process.exit 0

end PureVeirTest.Arena.FrontRun

def main := PureVeirTest.Arena.FrontRun.main
