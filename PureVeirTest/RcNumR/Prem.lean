import PureVeirTest.Loop.Prem
import PureVeirTest.RcFront2.RunDefs
import PureVeirTest.RcNumR.Src
import PureVeir.Proof.DirApply.FrontS
import PureVeirTest.RcNumR.Progs
import PureVeir.Proof.RcNumR.Front

/-!
# The premises of `rcFrontP_big_start`, evaluated, and VeIR's run with the plain allocator

`envP`: the environment with the plain allocator: `pgAlloc` and `pgFreeModel` for `pg_alloc`, `pg_free` and for the
allocator of the numbers, the model `kernelOracle` of the kernels. `runP`: VeIR's run of the emitted, printed and parsed module
from its start memory. `premP`: the computed premises by name, that the source returns `k`, and that the run is the first
alternative of the theorem: the value, count 1 of a number object, and as live new objects exactly its header and digits.
These are evaluations, not proofs.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Arena PureVeir.Proof.NumAlloc PureVeir.Proof.Loop
open PureVeir.Proof.Mpn (kernelNames kernelOracle)
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain
open PureVeirTest.RcNumAlloc (eN)
open PureVeirTest.Loop (linkL srcIs bad)
open PureVeirTest.RcFront2 (limbsVal)
open PureVeirTest.RcLive (rd)

namespace PureVeirTest.RcNumR

-- closed terms stay in the functions, so every number is computed by the run
set_option compiler.extract_closed false

lcnf_of crossT crossDs
lcnf_of edgeBelowT edgeBelowDs
lcnf_of edgeAboveT edgeAboveDs
lcnf_of closT closDs
lcnf_of dropT dropDs
lcnf_of cellT cellDs
lcnf_of cellTwiceT cellTwiceDs
lcnf_of cellDownT cellDownDs
lcnf_of tailT tailDs
lcnf_of modLessT modLessDs
lcnf_of modZeroT modZeroDs
lcnf_of modLastT modLastDs
lcnf_of modCopyT modCopyDs
lcnf_of twoT twoDs
lcnf_of selfT selfDs
lcnf_of factT factDs

/-- The environment with the plain allocator, also for the numbers. -/
def envP (ctx : WfIRContext OpCode) (mop : OperationPtr) : ModuleEnv ctx :=
  { moduleEnv ctx mop with externals := fun s =>
      if s = PureVeir.Compiler.sym "pg_alloc" ∨ s = PureVeir.Compiler.sym "pg_num_alloc" then some pgAlloc
      else if s = PureVeir.Compiler.sym "pg_free" ∨ s = PureVeir.Compiler.sym "pg_num_free" then some pgFreeModel
      else if s ∈ kernelNames.map PureVeir.Compiler.sym then some (kernelOracle s)
      else none }

/-- What a run leaves: the number, its count (`none`: a box), the addresses of the live new heap objects, the addresses that
    the result has, and the number of new heap objects. -/
structure ResP where
  num : Nat
  cnt : Option Nat
  live : List Nat
  want : List Nat
  new : Nat
  deriving DecidableEq, Repr

/-- VeIR's run of a module from its start memory with `l` bytes. -/
def runP (C : Compiled) (root : Name) (l : Nat := heapLimit) : Except String ResP := do
  let (ctx, mop) ← parseModule C.module.print
  let M := envP ctx mop
  let m := MemoryState.ofModule M l
  match interpretSym M (PureVeir.Compiler.sym (mangle (nameStr root))) #[] m with
  | .ok (m', #[.addr (.val p)]) =>
    let a := p.address.toNat
    let new := (m'.objects.toList.drop m.objects.size).filter (·.frame.isNone)
    let isBox := a % 2 == 1
    if !isBox && rd m' (a + 7) 1 != 250 then throw "the result is no number"
    return { num := if isBox then a / 2 else limbsVal m' (rd m' (a + 24) 8) (rd m' (a + 16) 8),
             cnt := if isBox then none else some (rd m' a 4),
             live := (new.filter (·.live)).map (·.base.toNat),
             want := if isBox then [] else [a, rd m' (a + 24) 8], new := new.length }
  | .ok _ => throw "the result is no address"
  | .ub _ => throw "undefined behaviour"
  | .fail _ => throw "the run fails"

/-- The run ends as `RunFreed` says. -/
def runOKP (r : ResP) (k : Nat) : Bool :=
  r.num == k && r.cnt == (if k < 2 ^ 63 then none else some 1) && r.live.length == r.want.length &&
    r.want.all r.live.contains

/-- The allocator and the kernels are external. -/
def exts (M : ModuleEnv ctx) : Bool :=
  ("pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: kernelNames).all fun n =>
    (M.functions[PureVeir.Compiler.sym n]?).isNone

/-- The emitted module, and the same with calls on registers. -/
def modP (ds : List (Decl .impure)) (root : Name) (K : Kd) (d : Bool) : Except String (Compiled × Compiled) := do
  let C ← match emitR eN root ds K with | .ok C => pure C | .error e => throw s!"emitter: {e}"
  let ap ← match applyFnRC (progC ds) with | .ok ap => pure ap | .error e => throw s!"pg_apply_1: {e}"
  return (C, dirMod d ap inlineDec C)

def premP (ds : List (Decl .impure)) (root : Name) (K : Kd) (lp on d : Bool) (k : Nat) :
    Except String (List (String × Bool)) := do
  let (C, D) ← modP ds root K d
  let (ctx, mop) ← parseModule (linkL lp false on D).module.print
  let M := envP ctx mop
  let X := cntOf eN root ds K
  let t := tableSD d C root X
  let r ← runP (linkL lp false on D) root
  return [("gate", rcCheckR 1000 eN root ds X), ("loop", loopChk lp t), ("out", rcOutL false on lp t),
    ("parsed", rcParsedL M Tm false on lp t (arMod false on (loopMod lp D))),
    ("tags", PureVeir.Proof.RcMain.Free.Reu.tagsRB X.dr), ("runtime", ownShapesB M Tm),
    ("budget", budgetB 100000 eN root ds), ("exts", exts M),
    ("start", decide ((MemoryState.ofModule M heapLimit).nextBase < 2 ^ 64)),
    ("source", srcIs (progFull ds) root k), ("run", runOKP r k)]

/-- What fails, for the three kinds of the emitter, with calls and with jumps, with and without tagged words and calls on
    registers. -/
def badP (ds : List (Decl .impure)) (root : Name) (k : Nat) : List String :=
  [Kd.br, .brn, .brd].flatMap fun K => [true, false].flatMap fun lp => [true, false].flatMap fun on =>
    [true, false].flatMap fun d => bad (premP ds root K lp on d k)

end PureVeirTest.RcNumR
