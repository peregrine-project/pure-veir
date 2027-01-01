import PureVeirTest.Arena.FrontRun
import PureVeirTest.RcMain.TreeEx
import PureVeir.Proof.RcNumAlloc.Defs
import PureVeir.Proof.Mpn.Kernels

/-!
# A module with two allocators, evaluated

`envOwn`: the environment: the arena's functions for `pg_alloc` and `pg_free`, `pgAlloc` and `pgFreeModel`
for `pg_num_alloc` and `pg_num_free`, the stand-in `kernelOracle` for the kernels. `modOwn`: the module of
the borrowing emitter linked with `ownFns`, printed and parsed. `premOwn`: the computed premises of
`rcFrontB_num`, by name. `runOwn`: VeIR's run of the parsed module over the arena.

`loopDs s f k`: `go s k`, where `go n a := if n = 0 then a else let r := a * f % 1000003; go (n - 1) (node r r r).1`:
each round has one product with the factor `f` and one object of the arena.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcBlink PureVeir.Proof.Arena PureVeir.Proof.NumAlloc
open PureVeir.Proof.Mpn (kernelOracle kernelNames)
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain
open PureVeirTest.Arena PureVeirTest.Arena.FrontRun
open PureVeirTest.RcLive (rd)

namespace PureVeirTest.RcNumAlloc

local notation "u8" => PureVeirTest.RcMain.u8

/-- The environment with both allocators. -/
def envOwn (ctx : WfIRContext OpCode) (mop : OperationPtr) : ModuleEnv ctx :=
  { moduleEnv ctx mop with externals := fun s =>
      if s = PureVeir.Compiler.sym "pg_num_alloc" then some pgAlloc
      else if s = PureVeir.Compiler.sym "pg_num_free" then some pgFreeModel
      else if s ∈ kernelNames.map PureVeir.Compiler.sym then some (kernelOracle s)
      else PureVeirTest.Arena.FrontRun.extAr s }

def goN : Name := `PureVeirTest.RcNumAlloc.go
def mainN : Name := `PureVeirTest.RcNumAlloc.main
/-- The erased variable: none of the programs here has one. -/
def eN : FVarId := ⟨`rcErased⟩

def goD (f : Nat) : Decl .impure := decl goN [72, 73] <| onZero 74 72
  (.let (lt 82 (nat 1)) <| .let (lt 83 (app2 ``Nat.sub 72 82)) <| .let (lt 84 (nat f)) <|
   .let (lt 85 (app2 ``Nat.mul 73 84)) <| .let (lt 86 (nat 1000003)) <| .let (lt 87 (app2 ``Nat.mod 85 86)) <|
   .let (lt 88 (.ctor cNode #[.fvar (v 87), .fvar (v 87), .fvar (v 87)])) <|
   .let (lt 89 (.oproj 1 (v 88))) <| .let (lt 90 (.fap goN #[.fvar (v 83), .fvar (v 89)])) <| go 80 90)
  (go 80 73)

def loopDs (s f k : Nat) : List (Decl .impure) :=
  [goD f, decl mainN [] (.let (lt 1 (nat s)) <| .let (lt 2 (nat k)) <|
    .let (lt 3 (.fap goN #[.fvar (v 1), .fvar (v 2)])) <| .return (v 3))]

/-- `main := x * y`. -/
def mulDs (x y : Nat) : List (Decl .impure) :=
  [decl mainN [] (.let (lt 1 (nat x)) <| .let (lt 2 (nat y)) <| .let (lt 3 (app2 ``Nat.mul 1 2)) <| .return (v 3))]

/-- The linked module, before printing. -/
def compOwn (ds : List (Decl .impure)) (root : Name) (projB alc on : Bool) : Except String Compiled :=
  match emitRCB0 eN root ds projB with
  | .ok C => let C' := arMod alc on C; .ok { C' with module := linkOwn C'.module }
  | .error e => .error s!"emitter: {e}"

/-- The computed premises of `rcFrontB_num`, by name. -/
def premOwn (ds : List (Decl .impure)) (root : Name) (projB alc on : Bool) :
    Except String (List (String × Bool)) := do
  let C ← match emitRCB0 eN root ds projB with | .ok C => pure C | .error e => throw s!"emitter: {e}"
  let (ctx, mop) ← parseModule (← compOwn ds root projB alc on).module.print
  let M := envOwn ctx mop
  return [("gate", rcCheckBB eN root ds projB), ("out", rcOutBA alc on eN root ds projB),
    ("parsed", rcParsedBA M Tm alc on eN root ds projB (arMod alc on C)), ("ar", rcArBB eN root ds projB),
    ("runtime", ownShapesB M Tm),
    ("exts", ("pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: kernelNames).all fun n =>
      (M.functions[sym n]?).isNone),
    ("start", decide ((MemoryState.ofModule M heapLimit).nextBase ≤ 2 ^ 20))]

/-- The bytes on the free lists of all classes (`freeBlocks` of `Arena/Lockstep.lean` reads the classes below 64). -/
def onListsAll (m : MemoryState) : Nat :=
  let rec go (k : Nat) : Nat → Nat → Nat
    | 0, _ => 0
    | n + 1, a => if a == 0 then 0 else 8 * k + go k n (rd m a 8)
  (List.range allocClasses).foldl (fun s k => s + go k 100000 (rd m (freeSlot k) 8)) 0

/-- What a run shows at the end: the number, the used bytes of the arena, the bytes on its free lists; the number
    of new objects (all of the second allocator or of the stack), the live ones among them, whether all lie
    behind the start memory. -/
structure Res where
  num : Nat
  used : Nat
  onLists : Nat
  new : Nat
  live : Nat
  behind : Bool
  deriving DecidableEq, Repr

/-- VeIR's run of a parsed module over the arena. -/
def runMod (C : Compiled) (root : Name) : Except String Res := do
  let (ctx, mop) ← parseModule C.module.print
  let M := envOwn ctx mop
  let m := startM M
  match interpretSym M (sym (mangle (nameStr root))) #[] m with
  | .ok (m', #[.addr (.val p)]) =>
    if p.address.toNat % 2 != 1 then throw "the result is no box"
    let new := m'.objects.toList.drop m.objects.size
    return { num := p.address.toNat / 2, used := rd m' allocState 8 - 2 ^ 20,
             onLists := onListsAll m', new := new.length,
             live := (new.filter (·.live)).length,
             behind := new.all fun o => decide (m.nextBase ≤ o.base.toNat) }
  | .ok _ => throw "the result is no address"
  | .ub _ => throw "undefined behaviour"
  | .fail _ => throw "the run fails"

/-- VeIR's run of the module of the borrowing emitter. -/
def runOwn (ds : List (Decl .impure)) (root : Name) (projB alc on : Bool) : Except String Res := do
  runMod (← compOwn ds root projB alc on) root

/-- All premises hold and the run returns `k` and leaves nothing in both allocators. -/
def okOwn (ds : List (Decl .impure)) (root : Name) (projB alc on : Bool) (k : Nat) : Bool :=
  (match premOwn ds root projB alc on with | .ok l => l.all (·.2) | .error _ => false) &&
  (match runOwn ds root projB alc on with
    | .ok r => r.num == k && r.used == r.onLists && r.live == 0 && r.behind
    | .error _ => false)

end PureVeirTest.RcNumAlloc
